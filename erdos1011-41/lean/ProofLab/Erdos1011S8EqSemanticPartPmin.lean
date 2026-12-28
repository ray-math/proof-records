import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Pmin
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hPmin : ∀ I ∈ P, ∃ K ∈ B,
      K &&& ((2 ^ 8 - 1) ^^^ R) = 0 ∧ I &&& K ≠ 0)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupPmin ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have hUnodup := erdos1011_capUniverse_nodup 8 ell alpha
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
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
  unfold erdos1011S8EqGroupPmin at h
  dsimp only at h
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp h
  have hI256 := huniv I hI
  have hfilter256 : ∀ K ∈ (erdos1011CapUniverse 8 ell alpha).filter
      (fun K => I &&& K != 0 &&
        K &&& ((2 ^ 8 - 1) ^^^ R) = 0), K < 256 :=
    fun K hK => huniv K (List.mem_filter.mp hK).1
  constructor
  · apply erdos1011_row_satisfies_lo
    unfold erdos1011RowSum
    simp only []
    rw [erdos1011_rowSum_append, hmapB _ _ hfilter256]
    have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0 &&
            K &&& ((2 ^ 8 - 1) ^^^ R) = 0)).map
          fun K => (1 : Int) *
            (if K ∈ B then (1 : Int) else 0)) =
        (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0 &&
            K &&& ((2 ^ 8 - 1) ^^^ R) = 0)).map
          fun K => if K ∈ B then (1 : Int) else 0) := by
      apply List.map_congr_left
      intro K _
      ring
    rw [h1, hfilterCard B hBU
      (fun K => I &&& K != 0 &&
        K &&& ((2 ^ 8 - 1) ^^^ R) = 0)]
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [erdos1011_s8eqValuation_p hI256]
    by_cases hIP : I ∈ P
    · rw [if_pos hIP]
      obtain ⟨K, hKB, hsub, hinter⟩ := hPmin I hIP
      have hcard : 0 < (B.filter (fun K =>
          (I &&& K != 0 &&
            K &&& ((2 ^ 8 - 1) ^^^ R) = 0) = true)).card :=
        Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr
          ⟨hKB, by simp [hinter]; exact hsub⟩⟩
      omega
    · rw [if_neg hIP]
      omega
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · apply erdos1011_codes_map_lt _ p hp
      intro K hK
      simp [erdos1011S8EqBCode]
      have := hfilter256 K hK
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp [erdos1011S8EqPCode]
      omega
