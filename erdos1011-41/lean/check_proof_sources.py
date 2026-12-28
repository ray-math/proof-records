#!/usr/bin/env python3
"""Verify source hashes, exact import coverage, and forbidden tokens for this proof package."""
from pathlib import Path
import hashlib,json,re
ROOT=Path(__file__).resolve().parent
m=json.loads((ROOT/'source-manifest.json').read_text()); local=m['modules']; external=set(m['external_modules']); paths={v['path'] for v in local.values()}; assert len(paths)==len(local)
assert {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean') if '.lake' not in p.relative_to(ROOT).parts}==paths|{'ProofLab.lean'},'missing or extra Lean source'
FORBIDDEN=[r'\bsorry\b',r'\badmit\b',r'\bnative_decide\b',r'^\s*(private\s+|protected\s+)?axiom\b',r'skipKernelTC|debug\.byAsSorry',r'\bunsafe\b',r'implemented_by|@\[extern']
# Nested Lean comments; preserve line structure and quoted strings. No skipped source files.
def strip_comments(s):
 out=[];i=0;depth=0;in_str=False
 while i<len(s):
  if depth:
   if s.startswith('/-',i):depth+=1;i+=2
   elif s.startswith('-/',i):depth-=1;i+=2
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif in_str:
   out.append(s[i]);
   if s[i]=='\\' and i+1<len(s):i+=1;out.append(s[i])
   elif s[i]=='"':in_str=False
   i+=1
  elif s.startswith('/-',i):depth=1;out.append(' ');i+=2
  elif s.startswith('--',i):
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:
   if s[i]=='"':in_str=True
   out.append(s[i]);i+=1
 assert depth==0,'unclosed block comment'
 return ''.join(out)
def imports(code):
 result=[]
 for line in code.splitlines():
  line=line.strip()
  if not line or line in ('module','prelude'):continue
  match=re.fullmatch(r'(?:(?:public|private)\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)',line)
  if not match:
   assert not re.match(r'(?:(?:public|private|meta)\s+)*import\b',line),line
   break
  result.append(match[1])
 return result
for name,v in local.items():
 p=ROOT/v['path'];b=p.read_bytes();assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256'],name
 code=strip_comments(b.decode());assert imports(code)==v['imports'],(name,'import mismatch')
 for n,line in enumerate(code.splitlines(),1):
  for pat in FORBIDDEN:assert not re.search(pat,line),(name,n,pat)
umbrella=strip_comments((ROOT/'ProofLab.lean').read_text());assert imports(umbrella)==[m['root']] and umbrella.strip()=='import '+m['root']
seen=set();used_external=set();todo=[m['root']]
while todo:
 name=todo.pop()
 if name in seen or name in used_external:continue
 if name in local:seen.add(name);todo.extend(local[name]['imports'])
 else:assert name in external,('unresolved import',name);used_external.add(name)
assert seen==set(local) and used_external==external,('orphans or unused external imports',set(local)-seen,external-used_external)
print(f'SOURCE CHECK PASS: {len(seen)} exact reachable local modules, {len(used_external)} external direct imports, 0 forbidden matches, 0 extra or missing Lean sources.')
