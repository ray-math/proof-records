import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Cov
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hAU : ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hcovA : Erdos1011Coverage 8 A)
    (hcovB : Erdos1011Coverage 8 B)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupCov ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  have hmapA : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqACode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ A then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_a (hL I hI))
  have hmapB : ∀ (L : List Nat) (c : Nat → Int),
      (∀ I ∈ L, I < 256) →
      ((L.map fun I => (erdos1011S8EqBCode I, c I)).map
          fun p => p.2 *
            erdos1011S8EqValuation ell E F A B P p.1).sum =
        (L.map fun I =>
          c I * (if I ∈ B then (1 : Int) else 0)).sum :=
    fun L c hL => erdos1011_rowSum_map_code
      (fun I hI => erdos1011_s8eqValuation_b (hL I hI))
  have hfilterCard : ∀ (Fam : Finset Nat),
      (∀ I ∈ Fam, I ∈ erdos1011CapUniverse 8 ell alpha) →
      ∀ p : Nat → Bool,
      (((erdos1011CapUniverse 8 ell alpha).filter p).map
          fun I => if I ∈ Fam then (1 : Int) else 0).sum =
        ((Fam.filter fun I => p I = true).card : Int) :=
    fun Fam hFam p =>
      erdos1011_sum_filter_ind_card hUnodup hFam p
  unfold erdos1011S8EqGroupCov at h
  dsimp only at h
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
  rw [List.mem_range] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hfilter256 : ∀ I ∈ (erdos1011CapUniverse 8 ell alpha).filter
      (fun I => I.testBit v), I < 256 :=
    fun I hI => huniv I (List.mem_filter.mp hI).1
  rcases h with rfl | rfl
  · constructor
    · apply erdos1011_row_satisfies_lo
      unfold erdos1011RowSum
      simp only []
      rw [hmapA _ _ hfilter256]
      have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => (1 : Int) *
              (if I ∈ A then (1 : Int) else 0)) =
          (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => if I ∈ A then (1 : Int) else 0) := by
        apply List.map_congr_left
        intro I _
        ring
      rw [h1, hfilterCard A hAU (fun I => I.testBit v)]
      obtain ⟨I, hIA, hIv⟩ := hcovA v hv
      have hcard : 0 < (A.filter
          (fun I => I.testBit v = true)).card :=
        Finset.card_pos.mpr
          ⟨I, Finset.mem_filter.mpr ⟨hIA, hIv⟩⟩
      omega
    · intro p hp
      apply erdos1011_codes_map_lt _ p hp
      intro I hI
      simp [erdos1011S8EqACode]
      have := hfilter256 I hI
      omega
  · constructor
    · apply erdos1011_row_satisfies_lo
      unfold erdos1011RowSum
      simp only []
      rw [hmapB _ _ hfilter256]
      have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => (1 : Int) *
              (if I ∈ B then (1 : Int) else 0)) =
          (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => I.testBit v)).map
            fun I => if I ∈ B then (1 : Int) else 0) := by
        apply List.map_congr_left
        intro I _
        ring
      rw [h1, hfilterCard B hBU (fun I => I.testBit v)]
      obtain ⟨I, hIB, hIv⟩ := hcovB v hv
      have hcard : 0 < (B.filter
          (fun I => I.testBit v = true)).card :=
        Finset.card_pos.mpr
          ⟨I, Finset.mem_filter.mpr ⟨hIB, hIv⟩⟩
      omega
    · intro p hp
      apply erdos1011_codes_map_lt _ p hp
      intro I hI
      simp [erdos1011S8EqBCode]
      have := hfilter256 I hI
      omega
