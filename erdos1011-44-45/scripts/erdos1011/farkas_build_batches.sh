#!/bin/bash
cd ~/workspace/proactivity/proof-lab
export PATH="$HOME/.elan/bin:$PATH"
for f in $(ls ProofLab/Erdos1011Farkas41Batch*.lean ProofLab/Erdos1011Farkas40Batch*.lean | sort -V); do
  mod=$(echo "$f" | sed 's|ProofLab/|ProofLab.|; s|\.lean$||')
  if [ -f ".lake/build/lib/lean/${mod//.//}.olean" ]; then
    # lake가 최신 여부를 판단하게 그대로 호출 (빠른 no-op)
    :
  fi
  echo "== $mod $(date +%H:%M:%S)"
  if lake build "$mod:olean" 2>&1 | grep -E "^error" -A 6; then
    echo "FAIL $mod"
  else
    echo "OK $mod"
  fi
done
echo ALL_DONE
