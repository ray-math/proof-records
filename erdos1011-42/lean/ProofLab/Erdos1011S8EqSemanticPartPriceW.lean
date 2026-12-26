import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_PriceW
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hPU : ∀ I ∈ P, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hW : erdos1011Weight P ≤ W)
    (hpriceW : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * erdos1011Weight P ≤
        (erdos1011Row (erdos1011CapUniverse 8 ell alpha) R J a b :
          Int) -
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            erdos1011LPKilled 8 ell E I)).sum) :
    ∀ r ∈ erdos1011S8EqGroupPriceW ell alpha allow R J W smax,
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
  unfold erdos1011S8EqGroupPriceW at h
  dsimp only at h
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, hsome⟩ := List.mem_filterMap.mp h
  rw [List.mem_range] at ha hb
  by_cases hcond : erdos1011Row
      (erdos1011CapUniverse 8 ell alpha) R J a b ≤
      ((List.range 11).flatMap fun a' =>
        (List.range 21).map fun b' =>
          erdos1011Row (erdos1011CapUniverse 8 ell alpha)
            R J a' b').foldr min 1000000 + 6
  · rw [if_pos hcond] at hsome
    obtain rfl := Option.some.inj hsome.symm
    constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only []
      rw [erdos1011_rowSum_append,
        hmapP _ _ (fun I hI => huniv I hI)]
      have h2weight : ((erdos1011CapUniverse 8 ell alpha).map
            fun I => (2 * (erdos1011Weight16 I : Int)) *
              (if I ∈ P then (1 : Int) else 0)).sum =
          2 * erdos1011Weight P := by
        rw [erdos1011_sum_map_ind_finset hUnodup hPU]
        unfold erdos1011Weight
        rw [Finset.mul_sum]
      rw [h2weight,
        erdos1011_rowSum_filterMap_code
          (code := fun I => 100 + I)
          (c := fun I =>
            (erdos1011Residue R J a b I : Int))
          (val := fun I => erdos1011LPKilled 8 ell E I)
          (cond := fun I => erdos1011Residue R J a b I = 0)
          (fun I hI => erdos1011_s8eqValuation_killed
            (by have := huniv I hI; omega))
          (fun I _ hI => by simp [hI])]
      have h := hpriceW a ha b hb
      omega
    · intro p hp
      rw [List.mem_append] at hp
      rcases hp with hp | hp
      · apply erdos1011_codes_map_lt _ p hp
        intro I hI
        simp [erdos1011S8EqPCode]
        have := huniv I hI
        omega
      · apply erdos1011_codes_filterMap_lt _ p hp
        intro I hI p hpe
        by_cases hres : erdos1011Residue R J a b I = 0
        · rw [if_pos hres] at hpe
          exact absurd hpe (by simp)
        · rw [if_neg hres] at hpe
          obtain rfl := Option.some.inj hpe.symm
          simp
          have := huniv I hI
          omega
  · rw [if_neg hcond] at hsome
    exact absurd hsome (by simp)
