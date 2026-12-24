import ProofLab.Erdos1011Universe

/- Erdős #1011, s=10, ℓ=9 universe 가격 데이터 (생성 파일,
scripts/erdos1011/gen_universe.py). q=55
 -/

/-- universe 간선: C9뿐. -/
def erdos1011EdgesU10L9 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)]

/-- universe 독립집합 마스크 151개 (리터럴). -/
def erdos1011UnivU10L9 : List Nat :=
  [   1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21,
   32, 33, 34, 36, 37, 40, 41, 42, 64, 65, 66, 68,
   69, 72, 73, 74, 80, 81, 82, 84, 85, 128, 129, 130,
   132, 133, 136, 137, 138, 144, 145, 146, 148, 149, 160, 161,
   162, 164, 165, 168, 169, 170, 256, 258, 260, 264, 266, 272,
   274, 276, 288, 290, 292, 296, 298, 320, 322, 324, 328, 330,
   336, 338, 340, 512, 513, 514, 516, 517, 520, 521, 522, 528,
   529, 530, 532, 533, 544, 545, 546, 548, 549, 552, 553, 554,
   576, 577, 578, 580, 581, 584, 585, 586, 592, 593, 594, 596,
   597, 640, 641, 642, 644, 645, 648, 649, 650, 656, 657, 658,
   660, 661, 672, 673, 674, 676, 677, 680, 681, 682, 768, 770,
   772, 776, 778, 784, 786, 788, 800, 802, 804, 808, 810, 832,
   834, 836, 840, 842, 848, 850, 852]

/-- 지지집합 코드 목록: 코드 = i*32 + 2|i|. -/
def erdos1011CodesU10L9 : List Nat :=
  [   34, 66, 130, 164, 258, 292, 324, 514, 548, 580, 644, 678,
   1026, 1060, 1092, 1156, 1190, 1284, 1318, 1350, 2050, 2084, 2116, 2180,
   2214, 2308, 2342, 2374, 2564, 2598, 2630, 2694, 2728, 4098, 4132, 4164,
   4228, 4262, 4356, 4390, 4422, 4612, 4646, 4678, 4742, 4776, 5124, 5158,
   5190, 5254, 5288, 5382, 5416, 5448, 8194, 8260, 8324, 8452, 8518, 8708,
   8774, 8838, 9220, 9286, 9350, 9478, 9544, 10244, 10310, 10374, 10502, 10568,
   10758, 10824, 10888, 16386, 16420, 16452, 16516, 16550, 16644, 16678, 16710, 16900,
   16934, 16966, 17030, 17064, 17412, 17446, 17478, 17542, 17576, 17670, 17704, 17736,
   18436, 18470, 18502, 18566, 18600, 18694, 18728, 18760, 18950, 18984, 19016, 19080,
   19114, 20484, 20518, 20550, 20614, 20648, 20742, 20776, 20808, 20998, 21032, 21064,
   21128, 21162, 21510, 21544, 21576, 21640, 21674, 21768, 21802, 21834, 24580, 24646,
   24710, 24838, 24904, 25094, 25160, 25224, 25606, 25672, 25736, 25864, 25930, 26630,
   26696, 26760, 26888, 26954, 27144, 27210, 27274]

/-- 크기별 가격표 (11*|R|+|J| 인덱스, 값은 16a+b). -/
def erdos1011CostsU10L9 : Array Nat :=
  #[   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 170, 10, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 170, 170, 10, 0, 0, 0, 0, 0, 0, 0,
   0, 136, 136, 138, 10, 0, 0, 0, 0, 0, 0,
   0, 136, 136, 136, 138, 10, 0, 0, 0, 0, 0,
   0, 136, 136, 120, 120, 104, 0, 0, 0, 0, 0,
   0, 102, 104, 104, 88, 72, 0, 0, 0, 0, 0,
   0, 68, 70, 72, 72, 56, 0, 0, 0, 0, 0,
   0, 51, 53, 54, 56, 40, 0, 0, 0, 0, 0,
   0, 34, 36, 38, 38, 40, 0, 0, 0, 0, 0]

def erdos1011PricesU10L9 (r k : Nat) : Nat × Nat :=
  let p := erdos1011CostsU10L9[11 * r + k]?.getD 0
  (p / 16, p % 16)

/-- 나쁜 행 목록. -/
def erdos1011BadU10L9 : List (Nat × Nat) :=
  []

/-- 나쁜 행 데이터: (R, J, 행 값, 기여분 목록). -/
def erdos1011BadDataU10L9 :
    List (Nat × Nat × Nat × List (Nat × Nat)) :=
  []


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L9_eq :
    erdos1011UnivU10L9 =
      erdos1011IndepMasks 10 erdos1011EdgesU10L9 := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_codesU10L9_eq :
    erdos1011CodesU10L9 =
      erdos1011UnivU10L9.map
        (fun i => i * 32 + 2 * erdos1011Weight16 i) := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L9_lt_check :
    erdos1011UnivU10L9.all (fun i => decide (i < 1024)) = true := by
  decide +kernel

theorem erdos1011_univU10L9_lt {i : Nat}
    (hi : i ∈ erdos1011UnivU10L9) : i < 1024 :=
  of_decide_eq_true
    (erdos1011_all_true erdos1011_univU10L9_lt_check hi)

/-- 검사 대상 크기 등급 (이항 bound가 부족한 등급). -/
def erdos1011ClassesU10L9 : List (Nat × Nat) :=
  [(4, 1), (4, 2), (5, 2), (5, 3), (6, 3), (6, 4), (6, 5), (6, 6), (7, 3), (7, 4), (7, 5), (7, 6), (7, 7), (8, 4), (8, 5), (8, 6), (8, 7), (8, 8), (9, 5), (9, 6), (9, 7), (9, 8), (9, 9), (10, 6), (10, 7), (10, 8), (10, 9), (10, 10)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_binomU10L9 :
    ∀ rs js : Fin 11, 1 ≤ js.val → js.val ≤ rs.val →
      (rs.val, js.val) ∉ erdos1011ClassesU10L9 →
      Erdos1011.Packing.Uniform.binomialRow 10 5 rs.val js.val
        (erdos1011PricesU10L9 rs.val js.val).1
        (erdos1011PricesU10L9 rs.val js.val).2 ≤
        erdos1011BoundSize 10 55 rs.val := by
  intro rs js h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases rs <;> fin_cases js <;> revert h1 h2 h3 <;> decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L9_nodup_check :
    erdos1011UnivU10L9.Nodup := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU10L9_alpha_check :
    erdos1011UnivU10L9.all
      (fun i => decide (erdos1011Weight16 i ≤ 5 ∧ i ≠ 0)) =
      true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_badDataU10L9_eq :
    erdos1011BadDataU10L9 =
      erdos1011BadDataOf erdos1011UnivU10L9
        erdos1011PricesU10L9 erdos1011BadU10L9 := by
  decide +kernel
