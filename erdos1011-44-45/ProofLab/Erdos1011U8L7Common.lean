import ProofLab.Erdos1011Universe

/- Erdős #1011, s=8, ℓ=7 universe 가격 데이터 (생성 파일,
scripts/erdos1011/gen_universe.py). q=30
 -/

/-- universe 간선: C7뿐. -/
def erdos1011EdgesU8L7 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]

/-- universe 독립집합 마스크 57개 (리터럴). -/
def erdos1011UnivU8L7 : List Nat :=
  [   1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21,
   32, 33, 34, 36, 37, 40, 41, 42, 64, 66, 68, 72,
   74, 80, 82, 84, 128, 129, 130, 132, 133, 136, 137, 138,
   144, 145, 146, 148, 149, 160, 161, 162, 164, 165, 168, 169,
   170, 192, 194, 196, 200, 202, 208, 210, 212]

/-- 지지집합 코드 목록: 코드 = i*32 + 2|i|. -/
def erdos1011CodesU8L7 : List Nat :=
  [   34, 66, 130, 164, 258, 292, 324, 514, 548, 580, 644, 678,
   1026, 1060, 1092, 1156, 1190, 1284, 1318, 1350, 2050, 2116, 2180, 2308,
   2374, 2564, 2630, 2694, 4098, 4132, 4164, 4228, 4262, 4356, 4390, 4422,
   4612, 4646, 4678, 4742, 4776, 5124, 5158, 5190, 5254, 5288, 5382, 5416,
   5448, 6148, 6214, 6278, 6406, 6472, 6662, 6728, 6792]

/-- 크기별 가격표 (9*|R|+|J| 인덱스, 값은 16a+b). -/
def erdos1011CostsU8L7 : Array Nat :=
  #[   0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 8, 0, 0, 0, 0, 0, 0, 0,
   0, 136, 8, 0, 0, 0, 0, 0, 0,
   0, 136, 136, 8, 0, 0, 0, 0, 0,
   0, 102, 102, 104, 8, 0, 0, 0, 0,
   0, 102, 102, 86, 70, 0, 0, 0, 0,
   0, 68, 70, 70, 38, 0, 0, 0, 0,
   0, 51, 53, 54, 38, 0, 0, 0, 0,
   0, 34, 36, 36, 38, 0, 0, 0, 0]

def erdos1011PricesU8L7 (r k : Nat) : Nat × Nat :=
  let p := erdos1011CostsU8L7[9 * r + k]?.getD 0
  (p / 16, p % 16)

/-- 나쁜 행 목록. -/
def erdos1011BadU8L7 : List (Nat × Nat) :=
  []

/-- 나쁜 행 데이터: (R, J, 행 값, 기여분 목록). -/
def erdos1011BadDataU8L7 :
    List (Nat × Nat × Nat × List (Nat × Nat)) :=
  []


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L7_eq :
    erdos1011UnivU8L7 =
      erdos1011IndepMasks 8 erdos1011EdgesU8L7 := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_codesU8L7_eq :
    erdos1011CodesU8L7 =
      erdos1011UnivU8L7.map
        (fun i => i * 32 + 2 * erdos1011Weight16 i) := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L7_lt_check :
    erdos1011UnivU8L7.all (fun i => decide (i < 1024)) = true := by
  decide +kernel

theorem erdos1011_univU8L7_lt {i : Nat}
    (hi : i ∈ erdos1011UnivU8L7) : i < 1024 :=
  of_decide_eq_true
    (erdos1011_all_true erdos1011_univU8L7_lt_check hi)

/-- 검사 대상 크기 등급 (이항 bound가 부족한 등급). -/
def erdos1011ClassesU8L7 : List (Nat × Nat) :=
  [(4, 2), (5, 2), (5, 3), (5, 4), (5, 5), (6, 3), (6, 4), (6, 5), (6, 6), (7, 4), (7, 5), (7, 6), (7, 7), (8, 5), (8, 6), (8, 7), (8, 8)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_binomU8L7 :
    ∀ rs js : Fin 9, 1 ≤ js.val → js.val ≤ rs.val →
      (rs.val, js.val) ∉ erdos1011ClassesU8L7 →
      Erdos1011.Packing.Uniform.binomialRow 8 4 rs.val js.val
        (erdos1011PricesU8L7 rs.val js.val).1
        (erdos1011PricesU8L7 rs.val js.val).2 ≤
        erdos1011BoundSize 8 30 rs.val := by
  intro rs js h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases rs <;> fin_cases js <;> revert h1 h2 h3 <;> decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L7_nodup_check :
    erdos1011UnivU8L7.Nodup := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU8L7_alpha_check :
    erdos1011UnivU8L7.all
      (fun i => decide (erdos1011Weight16 i ≤ 4 ∧ i ≠ 0)) =
      true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_badDataU8L7_eq :
    erdos1011BadDataU8L7 =
      erdos1011BadDataOf erdos1011UnivU8L7
        erdos1011PricesU8L7 erdos1011BadU8L7 := by
  decide +kernel
