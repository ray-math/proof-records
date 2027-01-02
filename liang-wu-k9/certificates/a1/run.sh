#!/bin/sh
# Reproduce the a=1 tcnt=0 certificate check.
# Needs: g++, and nauty geng (set GENG=/path/to/geng, or let this
# script download and build nauty 2.8.9 into ./nauty-build).
set -e
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o check_a1 check_a1.cpp
g++ -O2 -std=c++17 -o verify verify.cpp
if [ -z "$GENG" ]; then
  if command -v geng >/dev/null 2>&1; then GENG=geng;
  elif command -v nauty-geng >/dev/null 2>&1; then GENG=nauty-geng;
  else
    mkdir -p nauty-build && cd nauty-build
    if [ ! -x nauty2_8_9/geng ]; then
      curl -sL -o nauty.tar.gz https://pallini.di.uniroma1.it/nauty2_8_9.tar.gz
      tar xzf nauty.tar.gz
      (cd nauty2_8_9 && ./configure -q >/dev/null && make -j4 geng >/dev/null)
    fi
    cd ..
    GENG=./nauty-build/nauty2_8_9/geng
  fi
fi
echo "using geng: $GENG"
for n in 6 7 8 9 10 11 12 13 14 15; do "$GENG" -cq $n 14:14; done \
  | ./check_a1 extremal14.regen.txt witnesses.regen.txt
diff extremal14.txt extremal14.regen.txt && echo "extremal list matches"
diff witnesses.txt witnesses.regen.txt && echo "witnesses match"
./verify extremal14.txt witnesses.txt
