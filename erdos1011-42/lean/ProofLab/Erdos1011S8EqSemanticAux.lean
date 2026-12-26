import ProofLab.Erdos1011S8EqSemanticCore

/- ## 가족별 조건에서 오는 보조정리 -/

theorem erdos1011_killed_nonneg (s ell : Nat)
    (E : Nat → Nat → Bool) (I : Nat) :
    0 ≤ erdos1011LPKilled s ell E I := by
  unfold erdos1011LPKilled erdos1011LPInd
  split <;> omega

theorem erdos1011_killed_le_one (s ell : Nat)
    (E : Nat → Nat → Bool) (I : Nat) :
    erdos1011LPKilled s ell E I ≤ 1 := by
  unfold erdos1011LPKilled erdos1011LPInd
  split <;> omega

/-- q 값은 non-tight 족의 지시값이다. -/
theorem erdos1011_s8eqQVal_eq_ind (P B : Finset Nat) (J : Nat) :
    erdos1011S8EqQVal P B J =
      if J ∈ B.filter (fun K =>
          erdos1011Weight16 K < erdos1011CrossCount P K)
      then (1 : Int) else 0 := by
  unfold erdos1011S8EqQVal
  by_cases h : J ∈ B ∧
      erdos1011Weight16 J < erdos1011CrossCount P J <;> simp [h]

/-- q 값은 0 또는 1이다. -/
theorem erdos1011_s8eqQVal_zero_or_one (P B : Finset Nat) (J : Nat) :
    erdos1011S8EqQVal P B J = 0 ∨ erdos1011S8EqQVal P B J = 1 := by
  unfold erdos1011S8EqQVal
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 지배 조건 아래 exc 값은 음이 아니다. -/
theorem erdos1011_s8eqExcVal_nonneg {P B : Finset Nat}
    (hdom : ∀ J ∈ B,
      erdos1011Weight16 J ≤ erdos1011CrossCount P J) (J : Nat) :
    0 ≤ erdos1011S8EqExcVal P B J := by
  unfold erdos1011S8EqExcVal
  by_cases hJ : J ∈ B
  · rw [if_pos hJ]
    have h := hdom J hJ
    omega
  · rw [if_neg hJ]

/-- exc 상한 도출: weight(P)≤W, e≤emax, 반례 가정
e+surplus≥allow+1이면 slack≤W+emax-(allow+1)이라
개별 exc도 smax 이하이다 (W+emax≤allow+1+smax일 때). -/
theorem erdos1011_s8eq_exc_le {ell allow emax W smax : Nat}
    {E : Nat → Nat → Bool} {A B P : Finset Nat}
    (hPA : P ⊆ A)
    (hDC : ∀ I ∈ A,
      erdos1011Weight16 I ≤ erdos1011CrossCount B I)
    (hdom : ∀ J ∈ B,
      erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hW : erdos1011Weight P ≤ W)
    (hedge : (ell : Int) +
        ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int) ≤ emax)
    (hcontra : (allow : Int) + 1 ≤ (ell : Int) +
        ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int) + erdos1011Surplus A B)
    (hsmax : W + emax ≤ allow + 1 + smax) :
    ∀ J, erdos1011S8EqExcVal P B J ≤ smax := by
  have hsurp := erdos1011_surplus_le_weight_sub_slack A B P hPA hDC
  have hslack : erdos1011Slack P B ≤ smax := by omega
  intro J
  by_cases hJ : J ∈ B
  · have hsingle : erdos1011S8EqExcVal P B J ≤
        erdos1011Slack P B := by
      unfold erdos1011Slack erdos1011S8EqExcVal
      rw [if_pos hJ]
      apply Finset.single_le_sum
        (f := fun K => (erdos1011CrossCount P K : Int) -
          erdos1011Weight16 K) _ hJ
      intro K hK
      have h := hdom K hK
      omega
    omega
  · unfold erdos1011S8EqExcVal
    rw [if_neg hJ]
    omega

/-- Wcap 도출: priceW 부등식과 행 값 ≤2W+1인 가격이 있으면
weight(P)≤W이다. -/
theorem erdos1011_s8eq_weight_le_of_priceW {ell alpha R J W : Nat}
    {E : Nat → Nat → Bool} {P : Finset Nat}
    (hpriceW : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * erdos1011Weight P ≤
        (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
          Int) -
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            erdos1011LPKilled 8 ell E I)).sum)
    (hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
        Int) ≤ 2 * W + 1) :
    erdos1011Weight P ≤ W := by
  obtain ⟨a, ha, b, hb, hval⟩ := hWval
  have h := hpriceW a ha b hb
  have hnonneg : 0 ≤ ((erdos1011CapUniverse 8 ell alpha).map
      (fun I => (erdos1011Residue R J a b I : Int) *
        erdos1011LPKilled 8 ell E I)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hz
    have h1 : (0 : Int) ≤ erdos1011Residue R J a b I := by
      omega
    exact mul_nonneg h1 (erdos1011_killed_nonneg 8 ell E I)
  omega

/-- countP는 지시값 합과 같다. -/
theorem erdos1011_countP_eq_sum_ind {α : Type} (L : List α)
    (p : α → Bool) :
    (L.countP p : Int) =
      (L.map fun e => if p e then (1 : Int) else 0).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih]
      cases hp : p e <;> simp [hp] <;> omega

theorem erdos1011_row_satisfies_hi {coeffs : List (Nat × Int)}
    {x : Nat → Int} {hi : Int}
    (h : erdos1011RowSum ⟨coeffs, none, some hi⟩ x ≤ hi) :
    Erdos1011Row.Satisfies ⟨coeffs, none, some hi⟩ x := by
  refine ⟨fun b hb => by simp at hb, fun b hb => ?_⟩
  simp only [Option.mem_def, Option.some.injEq] at hb
  subst hb
  exact h

theorem erdos1011_row_satisfies_lo {coeffs : List (Nat × Int)}
    {x : Nat → Int} {lo : Int}
    (h : lo ≤ erdos1011RowSum ⟨coeffs, some lo, none⟩ x) :
    Erdos1011Row.Satisfies ⟨coeffs, some lo, none⟩ x := by
  refine ⟨fun b hb => ?_, fun b hb => by simp at hb⟩
  simp only [Option.mem_def, Option.some.injEq] at hb
  subst hb
  exact h

theorem erdos1011_row_satisfies_both {coeffs : List (Nat × Int)}
    {x : Nat → Int} {lo hi : Int}
    (hlo : lo ≤ erdos1011RowSum ⟨coeffs, some lo, some hi⟩ x)
    (hhi : erdos1011RowSum ⟨coeffs, some lo, some hi⟩ x ≤ hi) :
    Erdos1011Row.Satisfies ⟨coeffs, some lo, some hi⟩ x := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · simp only [Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact hlo
  · simp only [Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact hhi

