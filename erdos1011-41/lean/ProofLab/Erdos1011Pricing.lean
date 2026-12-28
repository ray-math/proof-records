/- Erdős #1011, n=46 결합 가격 인증서의 첫 Lean 조각 (2026-12-20).

범위 주의: 이 파일은 가격 행 검사 자체와, 검사가 통과하면 가격
보조정리가 요구하는 형태의 명제(모든 타이트 합집합 마스크 R과
독립 지지집합 마스크 J ⊆ R에 대해 행 값 < 2(q+1)인 가격 쌍 존재)를
얻는 다리까지만 형식화한다. supportSurplus ≤ q 자체는 여기서
증명하지 않는다. 그 단계는 Agrawal 레포
(prabhavag/erdos-1011-five-colour, Apache-2.0)의
`Erdos1011.Packing.Uniform.supportSurplus_le_of_values`
(UniformPacking.lean)가 맡으며, 그 가정이 정확히 아래
`erdos1011_exists_price_of_checkRange`의 결론을 Finset 언어로
옮긴 것이다. 잔여 그래프 분류·축소 등 나머지는 그 레포에 있고
이 레포에는 없으므로, n=46 전체 형식화는 그 레포 포크에서
이어가는 것이 현실적이다 (notes/erdos1011.md 참조).

가격 데이터 출처: 같은 레포 BinomialCertificate.lean의 (10,7)
기록과 UniformEightFive.lean의 costs 표 (2026-12-20, main
0eb5c08에서 열람. 로컬 클론 /tmp/erdos1011-agrawal은 없었음).
행 값 정의는 그 레포 UniformRows.lean의 residue/row와 같되,
합을 List.map+sum 대신 foldl로 적었다 (값은 동일).

검사 방식: native_decide는 Lean.ofReduceBool 공리를 추가하므로
쓰지 않고 decide +kernel만 쓴다. 커널 검사는 느리므로
(s=10 모델 한 개, R 64개 배치가 이 VM에서 수십 초) 전체
모델 열거는 나쁜 행(bad row) 차감 방식으로 줄여야 한다.
아래 s=8 모델은 최악 행 66을 달성하는 모델이라 q=33 검사를
전부(R 256개) 돌리고, s=10 모델은 첫 배치(R<64)만 돌린다.
이어서 나쁜 행 차감 보조정리와 s=8 나쁜 행 30개의 완전성
검사(배치 8개)를 추가했다.
-/

/-- 16비트 이하 마스크의 비트 수 (Agrawal UniformRows.weight16). -/
def erdos1011Weight16 (m : Nat) : Nat :=
  let pairs := m - ((m >>> 1) &&& 21845)
  let nibbles := (pairs &&& 13107) + ((pairs >>> 2) &&& 13107)
  let bytes := (nibbles + (nibbles >>> 4)) &&& 3855
  (bytes + (bytes >>> 8)) &&& 255

/-- 타이트 합집합 R 중 지지집합 J 밖에 있는 부분. -/
def erdos1011Outside (r j : Nat) : Nat := r ^^^ (r &&& j)

/-- 지지집합 후보 i의 초과분 (가격 a, b 기준). -/
def erdos1011Residue (r j a b i : Nat) : Nat :=
  if i &&& r = 0 then 0 else
    2 * erdos1011Weight16 i -
      (a * erdos1011Weight16 (i &&& erdos1011Outside r j) +
        if i &&& j = 0 then 0 else b)

/-- 가격 행 값: Agrawal `value U R J a b`의 마스크 버전. -/
def erdos1011Row (u : List Nat) (r j a b : Nat) : Nat :=
  erdos1011Weight16 j * (b + a * erdos1011Weight16 (erdos1011Outside r j)) +
    u.foldl (fun acc i => acc + erdos1011Residue r j a b i) 0

/-- 간선 목록으로 준 그래프의 비어 있지 않은 독립집합 마스크 전부. -/
def erdos1011IndepMasks (s : Nat) (edges : List (Nat × Nat)) : List Nat :=
  (List.range (2 ^ s)).filter fun m =>
    m != 0 && edges.all fun e => !(m.testBit e.1 && m.testBit e.2)

/-- 행별 가격 최적화에 쓰는 후보 범위 (pricing46.py의 a<12, b<41). -/
def erdos1011AllPairs : List (Nat × Nat) :=
  (List.range 12).flatMap fun a => (List.range 41).map fun b => (a, b)

/-- R ∈ [lo, lo+count)인 모든 행 검사. 가격은 표 가격을 먼저 시도하고,
실패하면 후보 전체에서 찾는다 (s=10의 (6,3) 크기 행이 이 경우). -/
def erdos1011CheckRange (u : List Nat) (prices : Nat → Nat → Nat × Nat)
    (q lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let r := lo + i
    u.all fun j => (j &&& r) != j ||
      (prices (erdos1011Weight16 r) (erdos1011Weight16 j) ::
        erdos1011AllPairs).any fun p =>
        decide (erdos1011Row u r j p.1 p.2 < 2 * (q + 1))

/-- s=8, ℓ=5 균일 가격표 (Agrawal UniformEightFive.costs). -/
def erdos1011Costs8 : Array Nat :=
  #[0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 170, 10, 0, 0, 0, 0, 153, 137, 10, 0, 0, 0,
    136, 136, 104, 9, 0, 0, 102, 104, 104, 56, 8, 0, 68, 70, 72, 40, 8, 0, 51, 53, 54, 40, 8, 0, 34,
    36, 38, 38, 8]

def erdos1011Prices8 (r k : Nat) : Nat × Nat :=
  let p := erdos1011Costs8[6 * r + k]?.getD 0
  (p / 16, p % 16)

/-- s=10, ℓ=7 이항 가격 기록 (Agrawal BinomialCertificate.records). -/
def erdos1011Record10_7 : Nat :=
  0x161408c2288821080200000000005094238ca318c2300c00000000018160d43310840900400000000006018461505314c401000000000018060d86619262980600000000000018061988520e802000000000000000180621894a80a000000000000000001806298a028000000000000000000018062c0b000000000000000000000018002c000000000000000000000000000

def erdos1011Prices10_7 (r j : Nat) : Nat × Nat :=
  let entry := erdos1011Record10_7 >>> (10 * (11 * r + j))
  (entry % 32, (entry >>> 5) % 32)

/-- s=8 최악 모델: C5(0..4) + 외곽 5,6,7이 모두 0,2와 인접 (간선 11개).
pricing46.py의 1,355개 모델 중 행 최댓값 66을 달성한다. -/
def erdos1011Edges8 : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(2,5),(0,6),(2,6),(0,7),(2,7)]

/-- 위 모델의 독립집합 마스크 (리터럴로 박아야 커널 검사가
매 행마다 목록을 다시 계산하지 않는다). -/
def erdos1011U8 : List Nat :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 34, 40, 42, 48, 50, 64, 66, 72, 74, 80, 82,
   96, 98, 104, 106, 112, 114, 128, 130, 136, 138, 144, 146, 160, 162, 168, 170, 176,
   178, 192, 194, 200, 202, 208, 210, 224, 226, 232, 234, 240, 242]

/-- s=10 별 모양 모델 하나: C5 + 중심 9, 잎 5..8, 각 외곽 정점은
대각 쌍과 인접 (간선 19개). pricing46.py의 400개 모델 중 하나. -/
def erdos1011Edges10 : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (9,5),(9,6),(9,7),(9,8),
   (1,5),(4,5),(1,6),(4,6),(2,7),(4,7),(2,8),(4,8),(0,9),(3,9)]

def erdos1011U10 : List Nat :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 33, 36, 37, 40, 41, 64, 65, 68, 69, 72, 73,
   96, 97, 100, 101, 104, 105, 128, 129, 130, 136, 137, 138, 160, 161, 168, 169, 192,
   193, 200, 201, 224, 225, 232, 233, 256, 257, 258, 264, 265, 266, 288, 289, 296, 297,
   320, 321, 328, 329, 352, 353, 360, 361, 384, 385, 386, 392, 393, 394, 416, 417, 424,
   425, 448, 449, 456, 457, 480, 481, 488, 489, 512, 514, 516, 528, 530, 532]

theorem erdos1011_all_true {α : Type} {p : α → Bool} {l : List α}
    (h : l.all p = true) {x : α} (hx : x ∈ l) : p x = true := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ hx => exact ih h.2 hx

theorem erdos1011_any_true {α : Type} {p : α → Bool} {l : List α}
    (h : l.any p = true) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

/-- 검사 통과 → 가격 보조정리의 cert 가정에 해당하는 명제 (마스크 버전).
Agrawal 쪽에서는 이 결론을 Finset의 value로 옮기는 다리
(UniformMasks.values_of_check의 일반화)가 추가로 필요하다. -/
theorem erdos1011_exists_price_of_checkRange {u : List Nat}
    {prices : Nat → Nat → Nat × Nat} {q lo count r j : Nat}
    (h : erdos1011CheckRange u prices q lo count = true)
    (hr : lo ≤ r ∧ r < lo + count) (hj : j ∈ u) (hjr : j &&& r = j) :
    ∃ a b, erdos1011Row u r j a b < 2 * (q + 1) := by
  have h1 := erdos1011_all_true h
    (x := r - lo) (List.mem_range.mpr (by omega))
  have h2 := erdos1011_all_true h1 hj
  rw [show lo + (r - lo) = r by omega, hjr] at h2
  simp only [bne_self_eq_false, Bool.false_or] at h2
  obtain ⟨p, -, hp⟩ := erdos1011_any_true h2
  exact ⟨p.1, p.2, of_decide_eq_true hp⟩


/- 나쁜 행(bad row) 차감 보조정리.
universe 족 U*의 행 값은 모델 족 U ⊆ U*의 행 값 이상이므로
(기여분이 전부 음이 아님), universe 행 값이 임계값 미만인 행은
모든 모델에서 자동으로 통과한다. 모델별로 직접 검사할 행은
universe 행 값이 임계값 이상인 나쁜 행뿐이다. s=8에서는
나쁜 행이 30개뿐이라, 모델 1,355개 전체 검사가
완전성 검사 1회 + 모델당 30행 검사로 줄어든다. -/

theorem erdos1011_foldl_add (f : Nat → Nat) :
    ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc i => acc + f i) init = init + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    omega

theorem erdos1011_row_eq (u : List Nat) (r j a b : Nat) :
    erdos1011Row u r j a b =
      erdos1011Weight16 j * (b + a * erdos1011Weight16 (erdos1011Outside r j)) +
        (u.map (erdos1011Residue r j a b)).sum := by
  unfold erdos1011Row
  rw [erdos1011_foldl_add]
  omega

theorem erdos1011_sum_le_of_sublist {l₁ l₂ : List Nat} (h : List.Sublist l₁ l₂) :
    l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => simp
  | cons a h ih => simp only [List.sum_cons]; omega
  | cons_cons a h ih => simp only [List.sum_cons]; omega

theorem erdos1011_row_le_of_sublist {u v : List Nat} (h : List.Sublist u v)
    (r j a b : Nat) :
    erdos1011Row u r j a b ≤ erdos1011Row v r j a b := by
  rw [erdos1011_row_eq, erdos1011_row_eq]
  have := erdos1011_sum_le_of_sublist (h.map (erdos1011Residue r j a b))
  omega

theorem erdos1011_sum_eq_of_perm {l₁ l₂ : List Nat} (h : List.Perm l₁ l₂) :
    l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => rw [ih₁, ih₂]

/-- 나쁜 행 차감의 등식 형태: universe가 모델 족과 제거된 지지집합들의
순열이면 행 값은 모델 행 값 + 제거 기여분 합이다. -/
theorem erdos1011_row_eq_add_removed {u v w : List Nat}
    (h : List.Perm v (u ++ w)) (r j a b : Nat) :
    erdos1011Row v r j a b =
      erdos1011Row u r j a b + (w.map (erdos1011Residue r j a b)).sum := by
  rw [erdos1011_row_eq, erdos1011_row_eq]
  have hsum := erdos1011_sum_eq_of_perm (h.map (erdos1011Residue r j a b))
  simp only [List.map_append, List.sum_append] at hsum
  omega

theorem erdos1011_row_eq_sub_removed {u v w : List Nat}
    (h : List.Perm v (u ++ w)) (r j a b : Nat) :
    erdos1011Row u r j a b =
      erdos1011Row v r j a b - (w.map (erdos1011Residue r j a b)).sum := by
  have := erdos1011_row_eq_add_removed h r j a b
  omega

/-- 나쁜 행 목록 검사: 목록에 든 행만 모델 족으로 직접 검사한다. -/
def erdos1011CheckBadRows (u : List Nat) (prices : Nat → Nat → Nat × Nat)
    (q : Nat) (bad : List (Nat × Nat)) : Bool :=
  bad.all fun p => match p with
    | (r, j) => decide (erdos1011Row u r j
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 2 * (q + 1))

/-- 나쁜 행 목록 완전성 검사 (r 구간 배치): 목록 밖 행은 universe
행 값이 이미 임계값 미만이다. -/
def erdos1011CheckBadCompleteRange (univ : List Nat)
    (prices : Nat → Nat → Nat × Nat) (q : Nat)
    (bad : List (Nat × Nat)) (lo count : Nat) : Bool :=
  (List.range count).all fun i =>
    let r := lo + i
    univ.all fun j => (j &&& r) != j || (r, j) ∈ bad ||
      decide (erdos1011Row univ r j
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 2 * (q + 1))

theorem erdos1011_bad_row_of_check {u : List Nat}
    {prices : Nat → Nat → Nat × Nat} {q : Nat} {bad : List (Nat × Nat)}
    (h : erdos1011CheckBadRows u prices q bad = true)
    {r j : Nat} (hmem : (r, j) ∈ bad) :
    erdos1011Row u r j
      (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 2 * (q + 1) := by
  unfold erdos1011CheckBadRows at h
  have h3 := erdos1011_all_true h hmem
  -- 베타/사영 축소만 먼저 한다. 그냥 exact하면 elaborator가
  -- weight16의 let을 펼쳐 식이 지수적으로 불어나 타임아웃난다.
  simp only [] at h3
  exact of_decide_eq_true h3

theorem erdos1011_complete_of_check {univ : List Nat}
    {prices : Nat → Nat → Nat × Nat} {q : Nat} {bad : List (Nat × Nat)}
    {lo count r j : Nat}
    (h : erdos1011CheckBadCompleteRange univ prices q bad lo count = true)
    (hr : lo ≤ r ∧ r < lo + count) (hj : j ∈ univ) (hjr : j &&& r = j) :
    (r, j) ∈ bad ∨
      erdos1011Row univ r j
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 2 * (q + 1) := by
  have h1 := erdos1011_all_true h
    (x := r - lo) (List.mem_range.mpr (by omega))
  have h2 := erdos1011_all_true h1 hj
  rw [show lo + (r - lo) = r by omega, hjr] at h2
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq] at h2
  exact h2

/-- 차감 논법의 핵심: 모델 족이 universe의 부분목록이면, 나쁜 행이
아닌 행은 universe 검사가 그대로 내려오고, 나쁜 행만 모델별로
검사하면 모든 행에서 가격 쌍이 존재한다. -/
theorem erdos1011_exists_price_of_badRows {u univ : List Nat}
    {prices : Nat → Nat → Nat × Nat} {q : Nat} {bad : List (Nat × Nat)}
    {r j : Nat}
    (hsub : List.Sublist u univ)
    (hcomplete : (r, j) ∈ bad ∨
      erdos1011Row univ r j
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 2 * (q + 1))
    (hbad : erdos1011CheckBadRows u prices q bad = true) :
    ∃ a b, erdos1011Row u r j a b < 2 * (q + 1) := by
  refine ⟨(prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1,
    (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2, ?_⟩
  rcases hcomplete with hmem | huniv
  · exact erdos1011_bad_row_of_check hbad hmem
  · have hle := erdos1011_row_le_of_sublist hsub r j (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).1 (prices (erdos1011Weight16 r) (erdos1011Weight16 j)).2
    omega

/-- s=8 universe: C5(0..4) + 고립점 3개의 간선. 모델 족은 전부
이 그래프 독립집합족(universe)의 부분목록이다. -/
def erdos1011Edges8Univ : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0)]

/-- universe 독립집합 마스크 87개 (리터럴). -/
def erdos1011Univ8 : List Nat :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 33,
   34, 36, 37, 40, 41, 42, 48, 50, 52, 64, 65, 66,
   68, 69, 72, 73, 74, 80, 82, 84, 96, 97, 98, 100,
   101, 104, 105, 106, 112, 114, 116, 128, 129, 130, 132, 133,
   136, 137, 138, 144, 146, 148, 160, 161, 162, 164, 165, 168,
   169, 170, 176, 178, 180, 192, 193, 194, 196, 197, 200, 201,
   202, 208, 210, 212, 224, 225, 226, 228, 229, 232, 233, 234,
   240, 242, 244]

/-- s=8 나쁜 행 30개: 표 가격으로 universe 행 값이 임계값 68 이상인
행 전부 (전부 정확히 68, 크기 (|R|,|J|)는 (6,3) 또는 (7,4)).
완전성은 아래 배치 검사로 증명한다. -/
def erdos1011Bad8 : List (Nat × Nat) :=
  [(63,37), (63,41), (63,42), (63,50), (63,52),
   (95,69), (95,73), (95,74), (95,82), (95,84),
   (127,101), (127,105), (127,106), (127,114), (127,116),
   (159,133), (159,137), (159,138), (159,146), (159,148),
   (191,165), (191,169), (191,170), (191,178), (191,180),
   (223,197), (223,201), (223,202), (223,210), (223,212)]

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_u8_eq : erdos1011U8 = erdos1011IndepMasks 8 erdos1011Edges8 := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_u10_eq : erdos1011U10 = erdos1011IndepMasks 10 erdos1011Edges10 := by
  decide +kernel

/- s=8 최악 모델 전체 검사: q=33, 즉 surplus ≤ 33 인증서의 행 부분.
간선 11 + 33 = 44 = n=46, s=8 허용량. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_check8_worst_model :
    erdos1011CheckRange erdos1011U8 erdos1011Prices8 33 0 256 = true := by
  decide +kernel

/- s=10 모델 첫 배치(R<64) 검사: q=62. 전체는 R 1024개를
16배치로 나눠야 하며, 모델 400개 전부는 나쁜 행 차감이 필요하다. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_check10_first_batch :
    erdos1011CheckRange erdos1011U10 erdos1011Prices10_7 62 0 64 = true := by
  decide +kernel

/- 나쁜 행 차감의 s=8 인스턴스. universe와 나쁜 행 목록의
완전성을 배치로 검사한다 (한 번에 검사하면 커널 메모리가
초과해 r 구간 32개씩 나눈다). -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ8_eq :
    erdos1011Univ8 = erdos1011IndepMasks 8 erdos1011Edges8Univ := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_u8_sublist_univ8 :
    List.Sublist erdos1011U8 erdos1011Univ8 := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_0 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 0 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_32 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 32 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_64 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 64 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_96 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 96 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_128 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 128 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_160 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 160 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_192 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 192 32 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_complete_224 :
    erdos1011CheckBadCompleteRange erdos1011Univ8 erdos1011Prices8 33
      erdos1011Bad8 224 32 = true := by
  decide +kernel

theorem erdos1011_bad8_complete {r j : Nat} (hr : r < 256)
    (hj : j ∈ erdos1011Univ8) (hjr : j &&& r = j) :
    (r, j) ∈ erdos1011Bad8 ∨
      erdos1011Row erdos1011Univ8 r j
        (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
        (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2
        < 2 * (33 + 1) := by
  have hcases : (0 ≤ r ∧ r < 0 + 32) ∨
      (32 ≤ r ∧ r < 32 + 32) ∨
      (64 ≤ r ∧ r < 64 + 32) ∨
      (96 ≤ r ∧ r < 96 + 32) ∨
      (128 ≤ r ∧ r < 128 + 32) ∨
      (160 ≤ r ∧ r < 160 + 32) ∨
      (192 ≤ r ∧ r < 192 + 32) ∨
      (224 ≤ r ∧ r < 224 + 32) := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_0 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_32 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_64 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_96 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_128 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_160 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_192 h hj hjr
  · exact erdos1011_complete_of_check erdos1011_bad8_complete_224 h hj hjr

/- 최악 모델의 나쁜 행 30개만 직접 검사. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_check_worst_model :
    erdos1011CheckBadRows erdos1011U8 erdos1011Prices8 33
      erdos1011Bad8 = true := by
  decide +kernel

/-- 차감 경로로 얻는 최악 모델의 가격 존재: 완전성 검사 1회와
나쁜 행 30개 검사만으로 모든 행이 통과한다. 모델 1,355개
전부로 넓히려면 모델 열거와 모델별 나쁜 행 검사가 남는다. -/
theorem erdos1011_exists_price8_worst_model_of_badRows
    {r j : Nat} (hr : r < 256) (hj : j ∈ erdos1011U8)
    (hjr : j &&& r = j) :
    ∃ a b, erdos1011Row erdos1011U8 r j a b < 2 * (33 + 1) :=
  erdos1011_exists_price_of_badRows erdos1011_u8_sublist_univ8
    (erdos1011_bad8_complete hr
      (List.Sublist.mem hj erdos1011_u8_sublist_univ8) hjr)
    erdos1011_bad8_check_worst_model
