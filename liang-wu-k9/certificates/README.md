# Certificates for the $k=9$ proof

See `../note.md` §10 for what each script checks and its scope.
Python scripts use only the standard library; run them from this
directory (they import each other). C++ scripts need a C++17 compiler.
No randomness is used.

```sh
# attachment facts (L1)-(L5), (Pair2), (Pend2), (Del2Pend)
python3 attach_lemma.py
python3 coverage.py
python3 coverage3.py
python3 coverage4.py

# branch-type finite enumeration (section 5); u7big takes several minutes
python3 check_finite.py selftest
python3 check_finite.py u7small
python3 check_finite.py u7big
python3 check_finite.py u6

# m = 6 mod 13 finite attachments, exceptional assembly, a=2 piece
g++ -O2 -std=c++17 -o check_fix3 check_fix3.cpp && ./check_fix3

# all-A base cases (corroboration of the paper argument)
g++ -O2 -std=c++17 -o check_alla check_alla.cpp && ./check_alla

# Charge Lemma, general pieces m <= 20, full base-piece classification
# (path/cycle/cap1/cap2/diamond; defect and triangle-cap pieces included)
python3 charge_check_generalized.py 20
# model validation: segment criterion vs exact longest path,
# token DP vs brute-force enumeration
python3 test_model.py
# delta = 1 classification (section 9), incl. m = 29 path shapes
python3 check_delta.py
# (E)/(P) neighbor-save and pendant bounds (section 9)
python3 check_generalized.py

# a=1 case: witness verification (no geng needed)
cd a1
g++ -O2 -std=c++17 -o verify verify.cpp && ./verify extremal14.txt witnesses.txt
# full regeneration (needs nauty geng; run.sh downloads/builds it if absent)
./run.sh
```

Expected results: `charge_check_generalized.py 20` reports
`shapes generated 46108`, counts with `checked: 88`, `tight0: 3`
(the $C_{12}$/$C_{12}^+$/$C_{13}$ special-selection shapes),
`special-m1: 2`, and `ub failures 0`. `test_model.py` reports
`segment tests 130049 mismatches 0` and `dp tests 1716 mismatches 0`.
`check_delta.py` reports $15$ shapes reaching the bound $s'-1$:
$7$ cycle $m=14$ shapes, $3$ representations of $P_9$, $\iota=0$
$m=2$ shapes, and the $m=1$ special piece; no cap shape survives.
Every other check reports $0$ failures; the only exceptions printed
are the known $C_{12}^+$ leaf exceptions in `attach_lemma.py`
(handled by (L2)/(L3b)).

Superseded corroboration (not used in the proof; an earlier draft's
piece model omitted defect/triangle-cap pieces): `charge_check.py`,
`enumerate_pieces2.cpp`, `check_borderline.py`, `check_singleton.py`
(with `classify.py`, `classify_small.py`). If run, `charge_check.py`
prints $14$ tight/$C_{12}$ "failures" at $X=\emptyset$, which are
the special-selection cases of note §8.
