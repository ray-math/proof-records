import ProofLab.Erdos1011Universe

/- Erdős #1011, s=9, ℓ=5 universe 가격 데이터 (생성 파일,
scripts/erdos1011/gen_universe.py). q=47
 -/

/-- universe 간선: C5뿐. -/
def erdos1011EdgesU9L5 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- universe 독립집합 마스크 175개 (리터럴). -/
def erdos1011UnivU9L5 : List Nat :=
  [   1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 33,
   34, 36, 37, 40, 41, 42, 48, 50, 52, 64, 65, 66,
   68, 69, 72, 73, 74, 80, 82, 84, 96, 97, 98, 100,
   101, 104, 105, 106, 112, 114, 116, 128, 129, 130, 132, 133,
   136, 137, 138, 144, 146, 148, 160, 161, 162, 164, 165, 168,
   169, 170, 176, 178, 180, 192, 193, 194, 196, 197, 200, 201,
   202, 208, 210, 212, 224, 225, 226, 228, 229, 232, 233, 234,
   240, 242, 244, 256, 257, 258, 260, 261, 264, 265, 266, 272,
   274, 276, 288, 289, 290, 292, 293, 296, 297, 298, 304, 306,
   308, 320, 321, 322, 324, 325, 328, 329, 330, 336, 338, 340,
   352, 353, 354, 356, 357, 360, 361, 362, 368, 370, 372, 384,
   385, 386, 388, 389, 392, 393, 394, 400, 402, 404, 416, 417,
   418, 420, 421, 424, 425, 426, 432, 434, 436, 448, 449, 450,
   452, 453, 456, 457, 458, 464, 466, 468, 480, 481, 482, 484,
   485, 488, 489, 490, 496, 498, 500]

/-- 지지집합 코드 목록: 코드 = i*32 + 2|i|. -/
def erdos1011CodesU9L5 : List Nat :=
  [   34, 66, 130, 164, 258, 292, 324, 514, 580, 644, 1026, 1060,
   1092, 1156, 1190, 1284, 1318, 1350, 1540, 1606, 1670, 2050, 2084, 2116,
   2180, 2214, 2308, 2342, 2374, 2564, 2630, 2694, 3076, 3110, 3142, 3206,
   3240, 3334, 3368, 3400, 3590, 3656, 3720, 4098, 4132, 4164, 4228, 4262,
   4356, 4390, 4422, 4612, 4678, 4742, 5124, 5158, 5190, 5254, 5288, 5382,
   5416, 5448, 5638, 5704, 5768, 6148, 6182, 6214, 6278, 6312, 6406, 6440,
   6472, 6662, 6728, 6792, 7174, 7208, 7240, 7304, 7338, 7432, 7466, 7498,
   7688, 7754, 7818, 8194, 8228, 8260, 8324, 8358, 8452, 8486, 8518, 8708,
   8774, 8838, 9220, 9254, 9286, 9350, 9384, 9478, 9512, 9544, 9734, 9800,
   9864, 10244, 10278, 10310, 10374, 10408, 10502, 10536, 10568, 10758, 10824, 10888,
   11270, 11304, 11336, 11400, 11434, 11528, 11562, 11594, 11784, 11850, 11914, 12292,
   12326, 12358, 12422, 12456, 12550, 12584, 12616, 12806, 12872, 12936, 13318, 13352,
   13384, 13448, 13482, 13576, 13610, 13642, 13832, 13898, 13962, 14342, 14376, 14408,
   14472, 14506, 14600, 14634, 14666, 14856, 14922, 14986, 15368, 15402, 15434, 15498,
   15532, 15626, 15660, 15692, 15882, 15948, 16012]

/-- 크기별 가격표 (10*|R|+|J| 인덱스, 값은 16a+b). -/
def erdos1011CostsU9L5 : Array Nat :=
  #[   0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 12, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 204, 12, 0, 0, 0, 0, 0, 0, 0,
   0, 204, 172, 12, 0, 0, 0, 0, 0, 0,
   0, 170, 170, 138, 12, 0, 0, 0, 0, 0,
   0, 136, 138, 138, 106, 10, 0, 0, 0, 0,
   0, 102, 104, 106, 74, 42, 10, 0, 0, 0,
   0, 68, 70, 72, 74, 42, 10, 0, 0, 0,
   0, 51, 53, 55, 56, 42, 10, 0, 0, 0,
   0, 34, 36, 38, 40, 40, 10, 0, 0, 0]

def erdos1011PricesU9L5 (r k : Nat) : Nat × Nat :=
  let p := erdos1011CostsU9L5[10 * r + k]?.getD 0
  (p / 16, p % 16)

/-- 나쁜 행 목록. -/
def erdos1011BadU9L5 : List (Nat × Nat) :=
  []

/-- 나쁜 행 데이터: (R, J, 행 값, 기여분 목록). -/
def erdos1011BadDataU9L5 :
    List (Nat × Nat × Nat × List (Nat × Nat)) :=
  []


set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5_eq :
    erdos1011UnivU9L5 =
      erdos1011IndepMasks 9 erdos1011EdgesU9L5 := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_codesU9L5_eq :
    erdos1011CodesU9L5 =
      erdos1011UnivU9L5.map
        (fun i => i * 32 + 2 * erdos1011Weight16 i) := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5_lt_check :
    erdos1011UnivU9L5.all (fun i => decide (i < 1024)) = true := by
  decide +kernel

theorem erdos1011_univU9L5_lt {i : Nat}
    (hi : i ∈ erdos1011UnivU9L5) : i < 1024 :=
  of_decide_eq_true
    (erdos1011_all_true erdos1011_univU9L5_lt_check hi)

/-- 검사 대상 크기 등급 (이항 bound가 부족한 등급). -/
def erdos1011ClassesU9L5 : List (Nat × Nat) :=
  [(4, 3), (5, 4), (5, 5), (6, 4), (6, 5), (6, 6), (7, 5), (7, 6), (7, 7), (8, 6), (8, 7), (8, 8), (9, 6), (9, 7), (9, 8), (9, 9)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_binomU9L5 :
    ∀ rs js : Fin 10, 1 ≤ js.val → js.val ≤ rs.val →
      (rs.val, js.val) ∉ erdos1011ClassesU9L5 →
      Erdos1011.Packing.Uniform.binomialRow 9 6 rs.val js.val
        (erdos1011PricesU9L5 rs.val js.val).1
        (erdos1011PricesU9L5 rs.val js.val).2 ≤
        erdos1011BoundSize 9 47 rs.val := by
  intro rs js h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases rs <;> fin_cases js <;> revert h1 h2 h3 <;> decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5_nodup_check :
    erdos1011UnivU9L5.Nodup := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univU9L5_alpha_check :
    erdos1011UnivU9L5.all
      (fun i => decide (erdos1011Weight16 i ≤ 6 ∧ i ≠ 0)) =
      true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_badDataU9L5_eq :
    erdos1011BadDataU9L5 =
      erdos1011BadDataOf erdos1011UnivU9L5
        erdos1011PricesU9L5 erdos1011BadU9L5 := by
  decide +kernel
