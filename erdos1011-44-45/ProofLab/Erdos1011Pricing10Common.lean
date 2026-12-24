import ProofLab.Erdos1011Pricing

/- Erdős #1011, s=10, ℓ=5 universe 가격 검사와 별 모양 모델 차감 준비.

universe는 C5(0..4)+고립점 5개의 독립집합족(351개)이다.
가격은 (|R|,|J|) 크기별로 자체 최적화했다 (a<12, b<16 전수,
파이썬 계산). Agrawal 이항 가격으로는 나쁜 행이 460개
(|J|≤6 기준)였지만, 최적 가격에서는 임계값 126=2(62+1)
이상이 되는 행이 100개뿐이다: 크기 (7,4) 50개(행 값 132,
가격 (5,11))와 (8,5) 50개(행 값 126, 가격 (3,12)).
나쁜 행의 구조는 정확히 R이 C5 전체와 외곽 2~3개를 포함하고
J가 대각 쌍과 R의 외곽 전체인 경우이며, `erdos1011IsBad10`
판정식과 나쁜 행 목록의 관계는 아래 검사로 증명한다.
따라서 별 모양 모델(e(R)=19)에서는 나쁜 행 100개만 모델별로
차감 검사하면 q=62, 즉 19+62=81(허용량)이 닫힌다
(모델 검사는 Erdos1011Pricing10Models 참조).

검사 방식은 s=9와 같은 decide +kernel 배치이다. 다만 행 수가
35,912개, 행마다 지지집합 351개라 그대로는 커널이 무겁다.
그래서 행 계산만 최적화한 `erdos1011Row10`으로 검사하고,
원래 행 값과 같다는 보조정리를 따로 증명한다:
- 가중치는 1024개 마스크의 popcount를 4비트씩 packed한
  큰 수 표에서 꺼낸다 (`erdos1011W10`).
- 지지집합은 코드 i*32+2|i| 목록으로 박아 둔다.
- J와 만나는 지지집합은 b ≥ 2|i|이면 기여분이 0이라
  교차 가중치 계산을 건너뛴다.
-/

/-- s=10 universe 간선: C5뿐. -/
def erdos1011Edges10Univ : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0)]

/-- universe 독립집합 마스크 351개 (리터럴). -/
def erdos1011Univ10 : List Nat :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 33,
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
   485, 488, 489, 490, 496, 498, 500, 512, 513, 514, 516, 517,
   520, 521, 522, 528, 530, 532, 544, 545, 546, 548, 549, 552,
   553, 554, 560, 562, 564, 576, 577, 578, 580, 581, 584, 585,
   586, 592, 594, 596, 608, 609, 610, 612, 613, 616, 617, 618,
   624, 626, 628, 640, 641, 642, 644, 645, 648, 649, 650, 656,
   658, 660, 672, 673, 674, 676, 677, 680, 681, 682, 688, 690,
   692, 704, 705, 706, 708, 709, 712, 713, 714, 720, 722, 724,
   736, 737, 738, 740, 741, 744, 745, 746, 752, 754, 756, 768,
   769, 770, 772, 773, 776, 777, 778, 784, 786, 788, 800, 801,
   802, 804, 805, 808, 809, 810, 816, 818, 820, 832, 833, 834,
   836, 837, 840, 841, 842, 848, 850, 852, 864, 865, 866, 868,
   869, 872, 873, 874, 880, 882, 884, 896, 897, 898, 900, 901,
   904, 905, 906, 912, 914, 916, 928, 929, 930, 932, 933, 936,
   937, 938, 944, 946, 948, 960, 961, 962, 964, 965, 968, 969,
   970, 976, 978, 980, 992, 993, 994, 996, 997, 1000, 1001, 1002,
   1008, 1010, 1012]

/-- 크기별 최적 가격표 (11*|R|+|J| 인덱스, 값은 16a+b). -/
def erdos1011Costs10 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 188, 14, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 188, 190, 14, 0, 0, 0, 0, 0, 0, 0,
   0, 187, 188, 172, 14, 0, 0, 0, 0, 0, 0,
   0, 170, 172, 172, 140, 12, 0, 0, 0, 0, 0,
   0, 136, 138, 140, 140, 108, 12, 0, 0, 0, 0,
   0, 102, 104, 106, 91, 76, 44, 12, 0, 0, 0,
   0, 68, 70, 72, 74, 60, 28, 12, 0, 0, 0,
   0, 51, 53, 55, 57, 42, 28, 12, 0, 0, 0,
   0, 34, 36, 38, 40, 42, 42, 12, 0, 0, 0]

def erdos1011Prices10 (r k : Nat) : Nat × Nat :=
  let p := erdos1011Costs10[11 * r + k]?.getD 0
  (p / 16, p % 16)

/-- 행 (r, j)의 가격 쌍. -/
def erdos1011Price10 (r j : Nat) : Nat × Nat :=
  erdos1011Prices10 (erdos1011Weight16 r) (erdos1011Weight16 j)

/-- 나쁜 행 100개: 최적 가격으로 universe 행 값이 126 이상인 행 전부.
완전성은 배치 검사(Erdos1011Pricing10Batch*)로 증명한다. -/
def erdos1011Bad10 : List (Nat × Nat) :=
  [(127,101), (127,105), (127,106), (127,114), (127,116),
   (191,165), (191,169), (191,170), (191,178), (191,180),
   (223,197), (223,201), (223,202), (223,210), (223,212),
   (255,229), (255,233), (255,234), (255,242), (255,244),
   (319,293), (319,297), (319,298), (319,306), (319,308),
   (351,325), (351,329), (351,330), (351,338), (351,340),
   (383,357), (383,361), (383,362), (383,370), (383,372),
   (415,389), (415,393), (415,394), (415,402), (415,404),
   (447,421), (447,425), (447,426), (447,434), (447,436),
   (479,453), (479,457), (479,458), (479,466), (479,468),
   (575,549), (575,553), (575,554), (575,562), (575,564),
   (607,581), (607,585), (607,586), (607,594), (607,596),
   (639,613), (639,617), (639,618), (639,626), (639,628),
   (671,645), (671,649), (671,650), (671,658), (671,660),
   (703,677), (703,681), (703,682), (703,690), (703,692),
   (735,709), (735,713), (735,714), (735,722), (735,724),
   (799,773), (799,777), (799,778), (799,786), (799,788),
   (831,805), (831,809), (831,810), (831,818), (831,820),
   (863,837), (863,841), (863,842), (863,850), (863,852),
   (927,901), (927,905), (927,906), (927,914), (927,916)]

/-- 나쁜 행 판정식: R이 C5 전체를 포함하고, J의 외곽 부분이
R의 외곽 부분과 같고, J의 C5 부분이 대각 쌍(크기 2)이며,
외곽 정점이 2개 또는 3개이다. 목록 멤버십 검사 대신 이
판정식을 쓰면 완전성 검사가 가벼워진다. -/
def erdos1011IsBad10 (r j : Nat) : Bool :=
  (r &&& 31) == 31 && (j >>> 5) == (r >>> 5) &&
    (erdos1011Weight16 (j &&& 31) == 2) &&
    (erdos1011Weight16 (r >>> 5) == 2 || erdos1011Weight16 (r >>> 5) == 3)

/-- popcount 표: m<1024의 가중치를 4비트씩 packed한 수. -/
def erdos1011WeightTable10 : Nat :=
  691891631198144392856559290268183413079358697706568855457126045549567151088131691256626159056844317618317923606893351643854468403619043166814076576414268406326350923042017063301076029212981813820886919023201834597812901077391424196553977413717454895703075866534550517438105614166057806665998121116531295109689203875226550385671292864339073848932627294921111414458750574984356947255711960357219955671903730422407417440176864161555058810512547260001497845276262617956733113709245299355299752976167191424794909384033701045106410182777541842746488003463172238779362120797824316313995566458595695663231716811629701661978332670584337785522496192446517623708042648828658246934940923359184773613698346691450602677467744274600681034513233152844416435211660154309936063013525879158435914870983724555214555273057434592165555363815217522168032015953599143577327254351958092045457434946665763835491478172321915335078720581711880441120768020105460112867763827221107738879880274733212236587000790378039248184331915894421225801759436105632157507993068486763007017993245207393048855564932976062782041797226457386880135454852809196006524511772020756940829358804825465443494801516909017007020981467251299052172145039322024649071247711858340863347335440

/-- 표 조회 가중치 (m<1024에서 erdos1011Weight16과 같다). -/
def erdos1011W10 (m : Nat) : Nat :=
  (erdos1011WeightTable10 >>> (4 * m)) &&& 15

/-- 지지집합 코드 목록: 코드 = i*32 + 2|i| (리터럴). -/
def erdos1011Univ10Codes : List Nat :=
  [34, 66, 130, 164, 258, 292, 324, 514, 580, 644, 1026, 1060,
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
   15532, 15626, 15660, 15692, 15882, 15948, 16012, 16386, 16420, 16452, 16516, 16550,
   16644, 16678, 16710, 16900, 16966, 17030, 17412, 17446, 17478, 17542, 17576, 17670,
   17704, 17736, 17926, 17992, 18056, 18436, 18470, 18502, 18566, 18600, 18694, 18728,
   18760, 18950, 19016, 19080, 19462, 19496, 19528, 19592, 19626, 19720, 19754, 19786,
   19976, 20042, 20106, 20484, 20518, 20550, 20614, 20648, 20742, 20776, 20808, 20998,
   21064, 21128, 21510, 21544, 21576, 21640, 21674, 21768, 21802, 21834, 22024, 22090,
   22154, 22534, 22568, 22600, 22664, 22698, 22792, 22826, 22858, 23048, 23114, 23178,
   23560, 23594, 23626, 23690, 23724, 23818, 23852, 23884, 24074, 24140, 24204, 24580,
   24614, 24646, 24710, 24744, 24838, 24872, 24904, 25094, 25160, 25224, 25606, 25640,
   25672, 25736, 25770, 25864, 25898, 25930, 26120, 26186, 26250, 26630, 26664, 26696,
   26760, 26794, 26888, 26922, 26954, 27144, 27210, 27274, 27656, 27690, 27722, 27786,
   27820, 27914, 27948, 27980, 28170, 28236, 28300, 28678, 28712, 28744, 28808, 28842,
   28936, 28970, 29002, 29192, 29258, 29322, 29704, 29738, 29770, 29834, 29868, 29962,
   29996, 30028, 30218, 30284, 30348, 30728, 30762, 30794, 30858, 30892, 30986, 31020,
   31052, 31242, 31308, 31372, 31754, 31788, 31820, 31884, 31918, 32012, 32046, 32078,
   32268, 32334, 32398]

/-- 최적화한 기여분. 코드 c에서 i = c>>>5, 2|i| = c&&&31을 꺼낸다.
J와 만나고 b ≥ 2|i|이면 기여분이 0이다. -/
def erdos1011Residue10 (r j out a b c : Nat) : Nat :=
  let i := c >>> 5
  if i &&& j = 0 then
    if i &&& r = 0 then 0 else (c &&& 31) - a * erdos1011W10 (i &&& out)
  else if b >= (c &&& 31) then 0
  else (c &&& 31) - (a * erdos1011W10 (i &&& out) + b)

/-- 최적화한 행 값. 원래 행 값과 같음은
`erdos1011_row10_eq`로 증명한다. -/
def erdos1011Row10 (r j a b : Nat) : Nat :=
  let out := erdos1011Outside r j
  erdos1011Weight16 j * (b + a * erdos1011Weight16 out) +
    erdos1011Univ10Codes.foldl
      (fun acc c => acc + erdos1011Residue10 r j out a b c) 0

/-- universe 완전성 검사 (r 구간 배치): 나쁜 행이 아닌 행은
universe 행 값이 임계값 126 미만이다. -/
def erdos1011Check10Range (lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let r := lo + i
    erdos1011Univ10.all fun j => (j &&& r) != j || erdos1011IsBad10 r j ||
      decide (erdos1011Row10 r j
        (erdos1011Prices10 (erdos1011W10 r) (erdos1011W10 j)).1
        (erdos1011Prices10 (erdos1011W10 r) (erdos1011W10 j)).2 < 126)

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_eq :
    erdos1011Univ10 = erdos1011IndepMasks 10 erdos1011Edges10Univ := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_w10_check :
    (List.range 1024).all (fun m => erdos1011W10 m == erdos1011Weight16 m)
      = true := by
  decide +kernel

theorem erdos1011_w10_eq {m : Nat} (hm : m < 1024) :
    erdos1011W10 m = erdos1011Weight16 m := by
  have h := erdos1011_all_true erdos1011_w10_check (List.mem_range.mpr hm)
  exact Nat.eq_of_beq_eq_true h

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10Codes_eq :
    erdos1011Univ10Codes =
      erdos1011Univ10.map (fun i => i * 32 + 2 * erdos1011Weight16 i) := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ10_lt_check :
    erdos1011Univ10.all (fun i => decide (i < 1024)) = true := by
  decide +kernel

theorem erdos1011_univ10_lt {i : Nat} (hi : i ∈ erdos1011Univ10) :
    i < 1024 :=
  of_decide_eq_true (erdos1011_all_true erdos1011_univ10_lt_check hi)

/-- 판정식이 참인 행은 나쁜 행 목록에 있다. r의 C5 부분이
전체가 아니면 판정식이 거짓이라 검사가 가볍다. -/
def erdos1011CheckBad10Mem : Bool :=
  (List.range 1024).all fun r =>
    (r &&& 31) != 31 ||
      erdos1011Univ10.all fun j =>
        !erdos1011IsBad10 r j || (r, j) ∈ erdos1011Bad10

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad10_mem_check : erdos1011CheckBad10Mem = true := by
  decide +kernel

theorem erdos1011_mem_bad10_of_isBad {r j : Nat} (hr : r < 1024)
    (hj : j ∈ erdos1011Univ10) (hbad : erdos1011IsBad10 r j = true) :
    (r, j) ∈ erdos1011Bad10 := by
  have h1 := erdos1011_all_true erdos1011_bad10_mem_check
    (List.mem_range.mpr hr)
  have hr31 : (r &&& 31) = 31 := by
    have hbad' := hbad
    unfold erdos1011IsBad10 at hbad'
    simp only [Bool.and_eq_true, beq_iff_eq] at hbad'
    exact hbad'.1.1.1
  rw [hr31] at h1
  simp only [bne_self_eq_false, Bool.false_or] at h1
  have h2 := erdos1011_all_true h1 hj
  rw [hbad] at h2
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

theorem erdos1011_and_r_ne_zero_of_and_j {i j r : Nat}
    (hjr : j &&& r = j) (h : i &&& j ≠ 0) : i &&& r ≠ 0 := by
  intro h3
  apply h
  have heq : i &&& j = (i &&& r) &&& j := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [← hjr]
    simp [Nat.testBit_and, Bool.and_comm, Bool.and_left_comm]
  rw [heq, h3]
  simp

theorem erdos1011_residue10_eq {i j r a b : Nat} (hi : i < 1024)
    (hjr : j &&& r = j) :
    erdos1011Residue10 r j (erdos1011Outside r j) a b
        (i * 32 + 2 * erdos1011Weight16 i) =
      erdos1011Residue r j a b i := by
  have hwi : 2 * erdos1011Weight16 i < 32 := by
    have h := erdos1011_w10_eq hi
    unfold erdos1011W10 at h
    have hle : (erdos1011WeightTable10 >>> (4 * i)) &&& 15 ≤ 15 :=
      Nat.and_le_right
    omega
  have hshift : (i * 32 + 2 * erdos1011Weight16 i) >>> 5 = i := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hmod : (i * 32 + 2 * erdos1011Weight16 i) &&& 31 =
      2 * erdos1011Weight16 i := by
    show (i * 32 + 2 * erdos1011Weight16 i) &&& (2 ^ 5 - 1) =
      2 * erdos1011Weight16 i
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hwout : erdos1011W10 (i &&& erdos1011Outside r j) =
      erdos1011Weight16 (i &&& erdos1011Outside r j) :=
    erdos1011_w10_eq (Nat.lt_of_le_of_lt Nat.and_le_left hi)
  unfold erdos1011Residue10 erdos1011Residue
  simp only [hshift, hmod, hwout]
  by_cases hj : i &&& j = 0
  · simp [hj]
  · have hr : i &&& r ≠ 0 := erdos1011_and_r_ne_zero_of_and_j hjr hj
    by_cases hb : b >= 2 * erdos1011Weight16 i
    · simp [hj, hr, hb]
      omega
    · simp [hj, hr, hb]

theorem erdos1011_foldl_map_code (l : List Nat) (g : Nat → Nat)
    (init : Nat) :
    (l.map (fun i => i * 32 + 2 * erdos1011Weight16 i)).foldl
        (fun acc c => acc + g c) init =
      l.foldl (fun acc i =>
        acc + g (i * 32 + 2 * erdos1011Weight16 i)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, ih]

theorem erdos1011_foldl_congr {l : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ l, f i = g i) (init : Nat) :
    l.foldl (fun acc i => acc + f i) init =
      l.foldl (fun acc i => acc + g i) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h a (List.mem_cons_self)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem a hi)) _

/-- 최적화한 행 값은 원래 행 값과 같다 (J ⊆ R인 행에서). -/
theorem erdos1011_row10_eq {r j a b : Nat} (hjr : j &&& r = j) :
    erdos1011Row10 r j a b = erdos1011Row erdos1011Univ10 r j a b := by
  unfold erdos1011Row10 erdos1011Row
  simp only []
  rw [erdos1011_univ10Codes_eq, erdos1011_foldl_map_code]
  congr 1
  exact erdos1011_foldl_congr
    (fun i hi => erdos1011_residue10_eq (erdos1011_univ10_lt hi) hjr) 0

/-- 배치 검사에서 행 단위 결론 추출: 나쁜 행이거나
universe 행 값이 임계값 미만이다. -/
theorem erdos1011_complete10_of_check {lo count r j : Nat}
    (h : erdos1011Check10Range lo count = true)
    (hr : lo ≤ r ∧ r < lo + count) (hr1024 : r < 1024)
    (hj : j ∈ erdos1011Univ10) (hjr : j &&& r = j) :
    erdos1011IsBad10 r j = true ∨
      erdos1011Row erdos1011Univ10 r j
        (erdos1011Price10 r j).1 (erdos1011Price10 r j).2 < 126 := by
  have h1 := erdos1011_all_true h
    (x := r - lo) (List.mem_range.mpr (by omega))
  have h2 := erdos1011_all_true h1 hj
  rw [show lo + (r - lo) = r by omega, hjr] at h2
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq] at h2
  rcases h2 with hbad | hrow
  · exact Or.inl hbad
  · refine Or.inr ?_
    rw [erdos1011_w10_eq hr1024,
      erdos1011_w10_eq (erdos1011_univ10_lt hj),
      erdos1011_row10_eq hjr] at hrow
    exact hrow
