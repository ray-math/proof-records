import ProofLab.Erdos1011S8EqRows
import ProofLab.Erdos1011PricingLPSemantic

/- Erdős #1011, s=8 등호 구조 시스템의 배정 접합
(2026-12-21 착수, 빌드 검증 전).

간선 지시 E, cover 족 F, 마스크 족 A B P에서 등호 구조 배정을
만들고, 가족별 조건 아래 모든 행(base LP 행 + 등호 구조 행)을
만족함을 보인다. base 행은 기존
erdos1011_lpValuation_satisfies_rows를 재사용한다 (배정이
코드 <2148에서 LP 배정과 같고 base 행 계수 코드가 전부
2148 미만임을 따로 보인다).

가족별 조건의 출처 (후속 조립에서 채울 것):
* ak: A/B 원소가 실제 잔여 그래프에서 독립 (killed=0)
* dc: DegreeCompatible (차수합 최대성)
* cov/rainAB: pulled 족 coverage/rainbow (양쪽)
* Pdom/Pmin: 최소 대표원 P의 지배/극소성
* BcovR/non-tight/qcrit: R=tight 합집합, q=non-tight 족
* surplus: 반례 가정 e+surplus≥allow+1 + surplus≤weight-slack
* bJ/singcap/priceW/Wcap: J=최대 크기 tight 원소
  (Erdos1011S8EqPrice의 패키지에서 도출)
* exc 상한 smax: weight(P)≤W, e≤emax, 반례 가정에서 도출
  (erdos1011_s8eq_exc_le 보조정리)

대표형 수송(dihedral×외곽 순열로 (R,J)를 대표 타입에 맞추는
단계)과 그래프에서 가족별 조건을 뽑는 단계는 후속이다. -/

/-- 초과분 값: J∈B이면 hits_P(J)-|J|, 아니면 0. -/
def erdos1011S8EqExcVal (P B : Finset Nat) (J : Nat) : Int :=
  if J ∈ B then
    (erdos1011CrossCount P J : Int) - erdos1011Weight16 J
  else 0

/-- non-tight 지시값: J∈B이고 hits_P(J)>|J|이면 1, 아니면 0. -/
def erdos1011S8EqQVal (P B : Finset Nat) (J : Nat) : Int :=
  if J ∈ B ∧ erdos1011Weight16 J < erdos1011CrossCount P J
  then 1 else 0

/-- 등호 구조 배정. 코드 규약은 Erdos1011S8EqRows 참조. -/
def erdos1011S8EqValuation (ell : Nat) (E : Nat → Nat → Bool)
    (F : List Nat) (A B P : Finset Nat) (j : Nat) : Int :=
  if j < 2148 then
    erdos1011LPValuation 8 ell E F j
  else if j < 2404 then
    if (j - 2148) ∈ A then 1 else 0
  else if j < 2660 then
    if (j - 2404) ∈ B then 1 else 0
  else if j < 2916 then
    if (j - 2660) ∈ P then 1 else 0
  else if j < 3172 then
    erdos1011S8EqExcVal P B (j - 2916)
  else
    erdos1011S8EqQVal P B (j - 3172)

theorem erdos1011_s8eqValuation_lp {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {j : Nat} (hj : j < 2148) :
    erdos1011S8EqValuation ell E F A B P j =
      erdos1011LPValuation 8 ell E F j := by
  unfold erdos1011S8EqValuation
  rw [if_pos hj]

theorem erdos1011_s8eqValuation_a {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 256) :
    erdos1011S8EqValuation ell E F A B P (erdos1011S8EqACode I) =
      if I ∈ A then 1 else 0 := by
  unfold erdos1011S8EqValuation erdos1011S8EqACode
  have h1 : ¬ 2148 + I < 2148 := by omega
  have h2 : 2148 + I < 2404 := by omega
  rw [if_neg h1, if_pos h2]
  have hsub : 2148 + I - 2148 = I := by omega
  rw [hsub]

theorem erdos1011_s8eqValuation_b {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 256) :
    erdos1011S8EqValuation ell E F A B P (erdos1011S8EqBCode I) =
      if I ∈ B then 1 else 0 := by
  unfold erdos1011S8EqValuation erdos1011S8EqBCode
  have h1 : ¬ 2404 + I < 2148 := by omega
  have h2 : ¬ 2404 + I < 2404 := by omega
  have h3 : 2404 + I < 2660 := by omega
  rw [if_neg h1, if_neg h2, if_pos h3]
  have hsub : 2404 + I - 2404 = I := by omega
  rw [hsub]

theorem erdos1011_s8eqValuation_p {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 256) :
    erdos1011S8EqValuation ell E F A B P (erdos1011S8EqPCode I) =
      if I ∈ P then 1 else 0 := by
  unfold erdos1011S8EqValuation erdos1011S8EqPCode
  have h1 : ¬ 2660 + I < 2148 := by omega
  have h2 : ¬ 2660 + I < 2404 := by omega
  have h3 : ¬ 2660 + I < 2660 := by omega
  have h4 : 2660 + I < 2916 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  have hsub : 2660 + I - 2660 = I := by omega
  rw [hsub]

theorem erdos1011_s8eqValuation_exc {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 256) :
    erdos1011S8EqValuation ell E F A B P (erdos1011S8EqExcCode I) =
      erdos1011S8EqExcVal P B I := by
  unfold erdos1011S8EqValuation erdos1011S8EqExcCode
  have h1 : ¬ 2916 + I < 2148 := by omega
  have h2 : ¬ 2916 + I < 2404 := by omega
  have h3 : ¬ 2916 + I < 2660 := by omega
  have h4 : ¬ 2916 + I < 2916 := by omega
  have h5 : 2916 + I < 3172 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
  have hsub : 2916 + I - 2916 = I := by omega
  rw [hsub]

theorem erdos1011_s8eqValuation_q {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 256) :
    erdos1011S8EqValuation ell E F A B P (erdos1011S8EqQCode I) =
      erdos1011S8EqQVal P B I := by
  unfold erdos1011S8EqValuation erdos1011S8EqQCode
  have h1 : ¬ 3172 + I < 2148 := by omega
  have h2 : ¬ 3172 + I < 2404 := by omega
  have h3 : ¬ 3172 + I < 2660 := by omega
  have h4 : ¬ 3172 + I < 2916 := by omega
  have h5 : ¬ 3172 + I < 3172 := by omega
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
  have hsub : 3172 + I - 3172 = I := by omega
  rw [hsub]

theorem erdos1011_s8eqValuation_edge {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {i j : Nat} (hi : i < 10) (hj : j < 10) :
    erdos1011S8EqValuation ell E F A B P (10 * i + j) =
      if E i j then 1 else 0 := by
  rw [erdos1011_s8eqValuation_lp (by omega),
    erdos1011_lpValuation_edge hi hj]

theorem erdos1011_s8eqValuation_killed {ell : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    {I : Nat} (hI : I < 1024) :
    erdos1011S8EqValuation ell E F A B P (100 + I) =
      erdos1011LPKilled 8 ell E I := by
  rw [erdos1011_s8eqValuation_lp (by omega),
    erdos1011_lpValuation_killed hI]
  rfl

/-- 배정 경계: exc 값 상한만 가정하면 전 코드에서 상한을 만족. -/
theorem erdos1011_s8eqValuation_bounds {ell smax : Nat}
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hexc0 : ∀ J, 0 ≤ erdos1011S8EqExcVal P B J)
    (hexc : ∀ J, erdos1011S8EqExcVal P B J ≤ smax) :
    ∀ j, j < 3428 → 0 ≤ erdos1011S8EqValuation ell E F A B P j ∧
      erdos1011S8EqValuation ell E F A B P j ≤
        (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1) := by
  intro j hj
  unfold erdos1011S8EqValuation
  by_cases h1 : j < 2148
  · rw [if_pos h1]
    have h := erdos1011_lpValuation_bounds (s := 8) (ell := ell)
      (E := E) (F := F) j h1
    refine ⟨h.1, ?_⟩
    by_cases hc : 2916 ≤ j ∧ j < 3172
    · omega
    · rw [if_neg hc]
      exact h.2
  by_cases h2 : j < 2404
  · rw [if_neg h1, if_pos h2]
    have hc : ¬ (2916 ≤ j ∧ j < 3172) := by omega
    rw [if_neg hc]
    split <;> omega
  by_cases h3 : j < 2660
  · rw [if_neg h1, if_neg h2, if_pos h3]
    have hc : ¬ (2916 ≤ j ∧ j < 3172) := by omega
    rw [if_neg hc]
    split <;> omega
  by_cases h4 : j < 2916
  · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
    have hc : ¬ (2916 ≤ j ∧ j < 3172) := by omega
    rw [if_neg hc]
    split <;> omega
  by_cases h5 : j < 3172
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    have hc : 2916 ≤ j ∧ j < 3172 := by omega
    rw [if_pos hc]
    exact ⟨hexc0 _, hexc _⟩
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
    have hc : ¬ (2916 ≤ j ∧ j < 3172) := by omega
    rw [if_neg hc]
    unfold erdos1011S8EqQVal
    split <;> omega

/- ## 행 합 보조정리 -/

/-- 코드 목록 행 합의 일반형. -/
theorem erdos1011_rowSum_map_code {x : Nat → Int} {L : List Nat}
    {code : Nat → Nat} {c val : Nat → Int}
    (hval : ∀ I ∈ L, x (code I) = val I) :
    ((L.map fun I => (code I, c I)).map
        fun p => p.2 * x p.1).sum =
      (L.map fun I => c I * val I).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
      have hI := hval I (by simp)
      have hrest : ∀ K ∈ L, x (code K) = val K :=
        fun K hK => hval K (List.mem_cons_of_mem _ hK)
      simp only [List.map_cons, List.sum_cons]
      rw [ih hrest, hI]

/-- 간선 코드 목록 행 합의 일반형. -/
theorem erdos1011_rowSum_map_edge_code {x : Nat → Int}
    {L : List (Nat × Nat)} {c : Int} {val : Nat × Nat → Int}
    (hval : ∀ e ∈ L, x (10 * e.1 + e.2) = val e) :
    ((L.map fun e => (10 * e.1 + e.2, c)).map
        fun p => p.2 * x p.1).sum =
      c * (L.map val).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
      have he := hval e (by simp)
      have hrest : ∀ f ∈ L, x (10 * f.1 + f.2) = val f :=
        fun f hf => hval f (List.mem_cons_of_mem _ hf)
      simp only [List.map_cons, List.sum_cons]
      rw [ih hrest, he]
      ring

/-- filterMap 코드 목록 행 합의 일반형 (priceW의 k 항). -/
theorem erdos1011_rowSum_filterMap_code {x : Nat → Int}
    {L : List Nat} {code : Nat → Nat} {c val : Nat → Int}
    {cond : Nat → Prop} [DecidablePred cond]
    (hval : ∀ I ∈ L, x (code I) = val I)
    (hcond : ∀ I ∈ L, cond I → c I = 0) :
    ((L.filterMap (fun I =>
        if cond I then none else some (code I, c I))).map
        fun p => p.2 * x p.1).sum =
      (L.map fun I => c I * val I).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
      have hI := hval I (by simp)
      have hrest : ∀ K ∈ L, x (code K) = val K :=
        fun K hK => hval K (List.mem_cons_of_mem _ hK)
      have hcrest : ∀ K ∈ L, cond K → c K = 0 :=
        fun K hK => hcond K (List.mem_cons_of_mem _ hK)
      by_cases hc : cond I
      · simp [List.filterMap_cons, hc, ih hrest hcrest,
          hcond I (by simp) hc]
      · simp [List.filterMap_cons, hc, ih hrest hcrest, hI]

/-- 지시변수 합은 Finset 합과 같다. -/
theorem erdos1011_sum_map_ind_finset {L : List Nat} (hL : L.Nodup)
    {F : Finset Nat} (hF : ∀ I ∈ F, I ∈ L) (c : Nat → Int) :
    (L.map fun I => c I * (if I ∈ F then (1 : Int) else 0)).sum =
      ∑ I ∈ F, c I := by
  rw [← List.sum_toFinset _ hL]
  have hsub : F ⊆ L.toFinset := by
    intro I hI
    exact List.mem_toFinset.mpr (hF I hI)
  rw [← Finset.sum_subset hsub
    (fun I _ hI => by simp [hI])]
  apply Finset.sum_congr rfl
  intro I hI
  simp [hI]

/-- 필터된 목록의 지시변수 합은 필터된 족의 원소 수와 같다. -/
theorem erdos1011_sum_filter_ind_card {U : List Nat} (hU : U.Nodup)
    {F : Finset Nat} (hF : ∀ I ∈ F, I ∈ U) (p : Nat → Bool) :
    ((U.filter p).map
        fun I => if I ∈ F then (1 : Int) else 0).sum =
      ((F.filter fun I => p I = true).card : Int) := by
  have h1 : ((U.filter p).map
        fun I => if I ∈ F then (1 : Int) else 0) =
      ((U.filter p).map
        fun I => (1 : Int) *
          (if I ∈ F.filter (fun I => p I = true)
            then (1 : Int) else 0)) := by
    apply List.map_congr_left
    intro I hI
    have hp : p I = true := (List.mem_filter.mp hI).2
    by_cases hIF : I ∈ F <;> simp [hIF, hp]
  rw [h1, erdos1011_sum_map_ind_finset (hU.filter p)
    (fun I hI => List.mem_filter.mpr
      ⟨hF I (Finset.mem_filter.mp hI).1,
        (Finset.mem_filter.mp hI).2⟩) (fun _ => 1)]
  simp

/-- cap universe는 중복이 없다. -/
theorem erdos1011_capUniverse_nodup (s ell alpha : Nat) :
    (erdos1011CapUniverse s ell alpha).Nodup := by
  unfold erdos1011CapUniverse
  exact (List.nodup_range).filter _

/-- 행 만족은 계수 코드에서의 배정값으로 결정된다. -/
theorem erdos1011_row_satisfies_congr {r : Erdos1011Row}
    {x y : Nat → Int}
    (h : ∀ p ∈ r.coeffs, x p.1 = y p.1) :
    r.Satisfies x ↔ r.Satisfies y := by
  have hsum : erdos1011RowSum r x = erdos1011RowSum r y := by
    unfold erdos1011RowSum
    congr 1
    apply List.map_congr_left
    intro p hp
    rw [h p hp]
  unfold Erdos1011Row.Satisfies
  rw [hsum]

/-- 계수 코드 상한의 일반형 (map). -/
theorem erdos1011_codes_map_lt {α : Type} {L : List α}
    {code : α → Nat} {c : α → Int} {bound : Nat}
    (h : ∀ a ∈ L, code a < bound) :
    ∀ p ∈ L.map (fun a => (code a, c a)), p.1 < bound := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  exact h a ha

/-- 계수 코드 상한의 일반형 (filterMap). -/
theorem erdos1011_codes_filterMap_lt {α : Type} {L : List α}
    {f : α → Option (Nat × Int)} {bound : Nat}
    (h : ∀ a ∈ L, ∀ p, f a = some p → p.1 < bound) :
    ∀ p ∈ L.filterMap f, p.1 < bound := by
  intro p hp
  obtain ⟨a, ha, hsome⟩ := List.mem_filterMap.mp hp
  exact h a ha p hsome
