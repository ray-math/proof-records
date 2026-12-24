import ProofLab.Erdos1011Pricing

/- Erdős #1011, s=8 잔여 모델 1,355개 전체의 나쁜 행 검사.

인코딩: C5(0..4) 고정, 추가 간선 후보 18개(사이클-외곽 15개 +
외곽-외곽 3개)를 18비트 마스크 e로 나타낸다. 모델은 추가 간선
6개(전체 간선 11개)이고 삼각형이 없는 e이며, 삼각형 금지는
금지 마스크 31개(외곽 정점+인접 사이클 쌍 15개는 추가 간선
2개로 삼각형이 완성되고, 외곽 쌍+사이클 정점 15개와 외곽
삼중 1개는 3개)로 인코딩한다. 모델 족 U_e는 universe
독립집합 중 추가 간선을 포함하지 않는 것들의 목록이다.

나쁜 행 30개는 universe 행 값이 정확히 68이라, 모델 행 값이
68 미만이려면 기여분이 양수인 지지집합이 하나라도 제거돼야
한다. 기여분이 양수인 지지집합은 행마다 4~6개뿐이고 각
기여분은 2이므로, 검사는 "행마다 제거되는 기여 지지집합이
있는가"로 축소된다. 이를 간선 마스크들의 목록으로 박아
e 전체(2^18개)를 16배치로 decide +kernel 검사한다.

범위 주의: U_e가 실제 잔여 그래프(C5+추가 간선)의 독립집합족과
같다는 것, valid 인코딩이 삼각형 없음과 동등하다는 것의
접합 증명은 아직 없다. 정의는 그 접합이 가능하도록 투명하게
적어 두었다 (possible 간선 목록과 edgeMask 정의 참조).
-/

/-- 추가 간선 후보 18개: 사이클-외곽 15개(정점 순서대로),
외곽-외곽 3개. 마스크 e의 k번째 비트가 k번째 후보의 존재. -/
def erdos1011Possible8 : List (Nat × Nat) :=
  [(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(2,5),(2,6),(2,7),
   (3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

/-- 지지집합 마스크 i가 포함하는 추가 간선 후보들의 마스크.
모델 e에서 i가 제거되는 조건은 (e &&& edgeMask i) != 0이다. -/
def erdos1011EdgeMask8 (i : Nat) : Nat :=
  ((List.range 18).filter fun k =>
    match erdos1011Possible8[k]? with
    | some (u, v) => i.testBit u && i.testBit v
    | none => false).foldl (fun acc k => acc + 2 ^ k) 0

/-- 모델 e의 지지집합 족: universe 중 추가 간선을 포함하지 않는 것. -/
def erdos1011ModelU8 (e : Nat) : List Nat :=
  erdos1011Univ8.filter fun i => (e &&& erdos1011EdgeMask8 i) == 0

/-- 삼각형을 만드는 추가 간선 마스크 31개 (부분마스크로 포함되면 금지). -/
def erdos1011Forbidden8 : List Nat :=
  [9, 72, 576, 4608, 4097, 18, 144, 1152, 9216, 8194, 36, 288, 2304, 18432, 16388, 32771, 32792, 32960, 34304, 45056, 65541, 65576, 65856, 68096, 86016, 131078, 131120, 131456, 134144, 155648, 229376]

/-- 모델 조건: 추가 간선 6개, 삼각형 없음. -/
def erdos1011Valid8 (e : Nat) : Bool :=
  erdos1011Weight16 (e &&& 65535) + erdos1011Weight16 (e >>> 16) == 6 &&
    erdos1011Forbidden8.all fun f => (e &&& f) != f

/-- 나쁜 행별 기여 지지집합의 간선 마스크 목록 (리터럴).
아래 erdos1011_badData8_eq가 계산식과 같음을 증명한다. -/
def erdos1011BadData8 : List (List Nat) :=
  [[131120, 134144, 155648, 229831], [131120, 131456, 155648, 232967], [131078, 131456, 155648, 233016], [131078, 131456, 134144, 258104], [131078, 131120, 134144, 258496], [65576, 68096, 86016, 229831], [65576, 65856, 86016, 232967], [65541, 65856, 86016, 233016], [65541, 65856, 68096, 258104], [65541, 65576, 68096, 258496], [32, 2048, 2080, 16384, 16416, 229831], [32, 256, 16384, 16416, 16640, 232967], [4, 256, 260, 16384, 16640, 233016], [4, 256, 260, 2048, 2052, 258104], [4, 32, 2048, 2052, 2080, 258496], [32792, 34304, 45056, 229831], [32792, 32960, 45056, 232967], [32771, 32960, 45056, 233016], [32771, 32960, 34304, 258104], [32771, 32792, 34304, 258496], [16, 1024, 1040, 8192, 8208, 229831], [16, 128, 8192, 8208, 8320, 232967], [2, 128, 130, 8192, 8320, 233016], [2, 128, 130, 1024, 1026, 258104], [2, 16, 1024, 1026, 1040, 258496], [8, 512, 520, 4096, 4104, 229831], [8, 64, 4096, 4104, 4160, 232967], [1, 64, 65, 4096, 4160, 233016], [1, 64, 65, 512, 513, 258104], [1, 8, 512, 513, 520, 258496]]

/-- 나쁜 행 검사의 축소형: 행마다 제거되는 기여 지지집합이 있는가. -/
def erdos1011Hit8 (e : Nat) : Bool :=
  erdos1011BadData8.all fun row => row.any fun m => (e &&& m) != 0

/-- e 구간 배치 검사: 유효 모델은 전부 hit이다. 유효 모델 수는
파이썬 열거로 1,355개이며, 아래 검사는 개수와 무관하게
2^18개 마스크 전체를 덮는다. -/
def erdos1011CheckModels8Range (lo count : Nat) : Bool :=
  (List.range count).all fun k =>
    let e := lo + k
    !erdos1011Valid8 e || erdos1011Hit8 e

theorem erdos1011_sum_filter_partition (l : List Nat) (p : Nat → Bool)
    (f : Nat → Nat) :
    ((l.filter p).map f).sum + ((l.filter fun i => !p i).map f).sum =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp] <;> omega

theorem erdos1011_mem_le_sum_map {l : List Nat} {f : Nat → Nat} {x : Nat}
    (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hx with
    | head => omega
    | tail _ hx => have := ih hx; omega

/- 나쁜 행 데이터 리터럴이 기여분 계산식과 같다. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_badData8_eq :
    erdos1011BadData8 = erdos1011Bad8.map fun p =>
      (erdos1011Univ8.filter fun i => decide (0 < erdos1011Residue p.1 p.2
        (erdos1011Prices8 (erdos1011Weight16 p.1)
          (erdos1011Weight16 p.2)).1
        (erdos1011Prices8 (erdos1011Weight16 p.1)
          (erdos1011Weight16 p.2)).2 i)).map erdos1011EdgeMask8 := by
  decide +kernel

/- 나쁜 행의 universe 행 값은 전부 정확히 68이다. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_bad8_univ_row_check :
    erdos1011Bad8.all (fun p => decide (erdos1011Row erdos1011Univ8 p.1 p.2
      (erdos1011Prices8 (erdos1011Weight16 p.1)
        (erdos1011Weight16 p.2)).1
      (erdos1011Prices8 (erdos1011Weight16 p.1)
        (erdos1011Weight16 p.2)).2 = 68)) = true := by
  decide +kernel

theorem erdos1011_bad8_univ_row {r j : Nat} (hmem : (r, j) ∈ erdos1011Bad8) :
    erdos1011Row erdos1011Univ8 r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2 = 68 := by
  have h := erdos1011_all_true erdos1011_bad8_univ_row_check hmem
  simp only [] at h
  exact of_decide_eq_true h

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_0 :
    erdos1011CheckModels8Range 0 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_16384 :
    erdos1011CheckModels8Range 16384 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_32768 :
    erdos1011CheckModels8Range 32768 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_49152 :
    erdos1011CheckModels8Range 49152 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_65536 :
    erdos1011CheckModels8Range 65536 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_81920 :
    erdos1011CheckModels8Range 81920 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_98304 :
    erdos1011CheckModels8Range 98304 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_114688 :
    erdos1011CheckModels8Range 114688 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_131072 :
    erdos1011CheckModels8Range 131072 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_147456 :
    erdos1011CheckModels8Range 147456 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_163840 :
    erdos1011CheckModels8Range 163840 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_180224 :
    erdos1011CheckModels8Range 180224 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_196608 :
    erdos1011CheckModels8Range 196608 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_212992 :
    erdos1011CheckModels8Range 212992 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_229376 :
    erdos1011CheckModels8Range 229376 16384 = true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_models8_batch_245760 :
    erdos1011CheckModels8Range 245760 16384 = true := by
  decide +kernel

theorem erdos1011_hit8_of_check {lo count e : Nat}
    (h : erdos1011CheckModels8Range lo count = true)
    (he : lo ≤ e ∧ e < lo + count) (hvalid : erdos1011Valid8 e = true) :
    erdos1011Hit8 e = true := by
  unfold erdos1011CheckModels8Range at h
  have h1 := erdos1011_all_true h
    (x := e - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (e - lo) = e by omega] at h1
  simp only [] at h1
  rw [hvalid] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  exact h1

theorem erdos1011_hit8_of_valid {e : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true) : erdos1011Hit8 e = true := by
  have hcases : (0 ≤ e ∧ e < 0+16384) ∨
      (16384 ≤ e ∧ e < 16384+16384) ∨
      (32768 ≤ e ∧ e < 32768+16384) ∨
      (49152 ≤ e ∧ e < 49152+16384) ∨
      (65536 ≤ e ∧ e < 65536+16384) ∨
      (81920 ≤ e ∧ e < 81920+16384) ∨
      (98304 ≤ e ∧ e < 98304+16384) ∨
      (114688 ≤ e ∧ e < 114688+16384) ∨
      (131072 ≤ e ∧ e < 131072+16384) ∨
      (147456 ≤ e ∧ e < 147456+16384) ∨
      (163840 ≤ e ∧ e < 163840+16384) ∨
      (180224 ≤ e ∧ e < 180224+16384) ∨
      (196608 ≤ e ∧ e < 196608+16384) ∨
      (212992 ≤ e ∧ e < 212992+16384) ∨
      (229376 ≤ e ∧ e < 229376+16384) ∨
      (245760 ≤ e ∧ e < 245760+16384) := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_0 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_16384 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_32768 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_49152 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_65536 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_81920 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_98304 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_114688 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_131072 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_147456 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_163840 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_180224 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_196608 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_212992 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_229376 h hvalid
  · exact erdos1011_hit8_of_check erdos1011_models8_batch_245760 h hvalid

/-- 유효 모델에서는 나쁜 행마다 기여 지지집합이 제거돼
모델 행 값이 임계값 68 아래로 내려간다. -/
theorem erdos1011_bad8_row_model {e r j : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true) (hmem : (r, j) ∈ erdos1011Bad8) :
    erdos1011Row (erdos1011ModelU8 e) r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2 < 68 := by
  have hhit := erdos1011_hit8_of_valid he hvalid
  unfold erdos1011Hit8 at hhit
  rw [erdos1011_badData8_eq] at hhit
  have hrow := erdos1011_all_true hhit (List.mem_map_of_mem hmem)
  obtain ⟨m, hm, hme⟩ := erdos1011_any_true hrow
  simp only [] at hm
  obtain ⟨i, hi, him⟩ := List.mem_map.mp hm
  rw [List.mem_filter] at hi
  obtain ⟨hiuniv, hires⟩ := hi
  have hires' : 0 < erdos1011Residue r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2 i :=
    of_decide_eq_true hires
  have hremoved : i ∈ erdos1011Univ8.filter
      (fun i => !((e &&& erdos1011EdgeMask8 i) == 0)) := by
    rw [List.mem_filter]
    refine ⟨hiuniv, ?_⟩
    rw [← him] at hme
    simp only [bne_iff_ne, ne_eq] at hme
    simp [hme]
  have hpart := erdos1011_sum_filter_partition erdos1011Univ8
    (fun i => (e &&& erdos1011EdgeMask8 i) == 0)
    (erdos1011Residue r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2)
  have hle := erdos1011_mem_le_sum_map (f := erdos1011Residue r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2)
    hremoved
  have huniv := erdos1011_bad8_univ_row hmem
  rw [erdos1011_row_eq] at huniv ⊢
  unfold erdos1011ModelU8
  omega

/-- s=8 모델 전체에 대한 가격 존재: 유효 모델 1,355개 전부,
모든 타이트 합집합 R과 지지집합 J ⊆ R에서 행 값 < 2(33+1)인
가격 쌍이 있다. 나쁜 행 아닌 행은 universe 검사가 내려오고,
나쁜 행은 위 배치 검사가 처리한다. -/
theorem erdos1011_exists_price8_model {e r j : Nat} (he : e < 262144)
    (hvalid : erdos1011Valid8 e = true) (hr : r < 256)
    (hj : j ∈ erdos1011ModelU8 e) (hjr : j &&& r = j) :
    ∃ a b, erdos1011Row (erdos1011ModelU8 e) r j a b < 2 * (33 + 1) := by
  refine ⟨(erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1,
    (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2, ?_⟩
  have hjuniv : j ∈ erdos1011Univ8 :=
    List.Sublist.mem hj List.filter_sublist
  rcases erdos1011_bad8_complete hr hjuniv hjr with hmem | huniv
  · have := erdos1011_bad8_row_model he hvalid hmem
    omega
  · have hle := erdos1011_row_le_of_sublist (u := erdos1011ModelU8 e)
      (v := erdos1011Univ8) List.filter_sublist r j
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).1
      (erdos1011Prices8 (erdos1011Weight16 r) (erdos1011Weight16 j)).2
    omega
