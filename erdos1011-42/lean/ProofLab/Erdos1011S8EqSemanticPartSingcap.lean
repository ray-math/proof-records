import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Singcap
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hW : erdos1011Weight P ≤ W)
    (hsingcap : ∀ v : Nat, v < 8 → R.testBit v = true →
      ¬ J.testBit v = true →
      ((P.filter (fun I => I.testBit v = true)).card : Int) ≤
        erdos1011Weight16 J) :
    ∀ r ∈ erdos1011S8EqGroupSingcap ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hmapP : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqPCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ P then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_p (hL I hI))
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupSingcap at h
  dsimp only at h
  obtain ⟨v, hv, hsome⟩ := List.mem_filterMap.mp h
  rw [List.mem_range] at hv
  by_cases hcond : R.testBit v && !J.testBit v
  · rw [if_pos hcond] at hsome
    obtain rfl := Option.some.inj hsome.symm
    simp only [Bool.and_eq_true, Bool.not_eq_true] at hcond
    obtain ⟨hRv, hJv⟩ := hcond
    have hfilter256 : ∀ I ∈
        (erdos1011CapUniverse 8 ell alpha).filter
          (fun I => I.testBit v), I < 256 :=
      fun I hI => huniv I (List.mem_filter.mp hI).1
    constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only []
      rw [hmapP _ _ hfilter256]
      have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => (1 : Int) *
              (if I ∈ P then (1 : Int) else 0)) =
          (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => if I ∈ P then (1 : Int) else 0) := by
        apply List.map_congr_left
        intro I _
        ring
      rw [h1, hfilterCard P hPU (fun I => I.testBit v)]
      exact hsingcap v hv hRv (fun hj => by simp [hj] at hJv)
    · intro p hp
      apply erdos1011_codes_map_lt _ p hp
      intro I hI
      simp [erdos1011S8EqPCode]
      have := hfilter256 I hI
      omega
  · rw [if_neg hcond] at hsome
    exact absurd hsome (by simp)
