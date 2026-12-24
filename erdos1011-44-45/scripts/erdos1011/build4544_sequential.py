import os,re,subprocess,time
os.chdir(os.path.expanduser('~/workspace/proactivity/proof-lab'))
env=dict(os.environ); env['PATH']=os.path.expanduser('~/.elan/bin')+':'+env['PATH']
def imports(mod):
    p=mod.replace('.','/')+'.lean'
    if not os.path.exists(p): return []
    return re.findall(r'^\s*(?:public\s+)?import\s+([\w\.]+)',open(p,errors='ignore').read(),re.M)
seen=set();order=[]
def visit(m):
    if m in seen:return
    seen.add(m)
    for d in imports(m):
        if d.startswith('ProofLab.'):visit(d)
    order.append(m)
visit('ProofLab.Erdos1011Hard44')
def stale(m):
    o='.lake/build/lib/lean/'+m.replace('.','/')+'.olean'
    s=m.replace('.','/')+'.lean'
    return (not os.path.exists(o)) or os.path.getmtime(s)>os.path.getmtime(o)
todo=[m for m in order if stale(m)]
print(f'closure {len(order)} todo {len(todo)}',flush=True)
failed=set();done=0
log=open('/tmp/build4544.log','a')
for i,m in enumerate(todo):
    if [d for d in imports(m) if d in failed]:
        failed.add(m);print(f'[{i+1}/{len(todo)}] SKIP {m} dep-failed',flush=True);continue
    for attempt in range(3):
        waited=0
        while True:
            avail=int(subprocess.run(['bash','-c',"free -m | awk 'NR==2{print $7}'"],capture_output=True,text=True).stdout.strip())
            if avail>=1500:break
            if waited==0:print(f'  mem-gate avail={avail} before {m}',flush=True)
            time.sleep(15);waited+=15
            if waited>900:break
        t=time.time();r=subprocess.run(['lake','build',m+':olean'],env=env,capture_output=True,text=True);dt=time.time()-t
        log.write(f'\n=== {m} attempt{attempt} rc={r.returncode} {dt:.1f}s ===\n'+r.stdout[-3000:]+r.stderr[-3000:]);log.flush()
        if r.returncode==0:
            done+=1;print(f'[{i+1}/{len(todo)}] OK {m} {dt:.1f}s',flush=True);break
        oom='code 137' in r.stdout+r.stderr
        print(f'[{i+1}/{len(todo)}] FAIL {m} {dt:.1f}s rc={r.returncode} oom={oom} attempt={attempt}',flush=True)
        if not oom or attempt==2:
            failed.add(m);print((r.stdout+r.stderr)[-2000:],flush=True);break
        time.sleep(30)
print(f'DONE ok={done} failed_or_skipped={len(failed)}',flush=True)
print('FAILED:',sorted(failed),flush=True)
