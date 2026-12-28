import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Dc
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hAU : ∀ I ∈ A, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hBU : ∀ I ∈ B, I ∈ erdos1011CapUniverse 8 ell alpha)
    (hDC : Erdos1011DegreeCompatible A B)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupDc ell alpha allow R J W smax,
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
  unfold erdos1011S8EqGroupDc at h
  dsimp only at h
  obtain ⟨I, hI, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hI256 := huniv I hI
  have hinter : ∀ K ∈ (erdos1011CapUniverse 8 ell alpha).filter
      (fun K => I &&& K != 0), K < 256 :=
    fun K hK => huniv K (List.mem_filter.mp hK).1
  have hsumB : (((erdos1011CapUniverse 8 ell alpha).filter
        (fun K => I &&& K != 0)).map
        fun K => (-1 : Int) *
          (if K ∈ B then (1 : Int) else 0)).sum =
      -(erdos1011CrossCount B I : Int) := by
    have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0)).map
          fun K => (-1 : Int) *
            (if K ∈ B then (1 : Int) else 0)) =
        (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0)).map
          fun K => (0 : Int) -
            (if K ∈ B then (1 : Int) else 0)) := by
      apply List.map_congr_left
      intro K _
      ring
    rw [h1, erdos1011_sum_map_sub_int,
      hfilterCard B hBU (fun K => I &&& K != 0)]
    simp [erdos1011CrossCount]
  have hsumA : (((erdos1011CapUniverse 8 ell alpha).filter
        (fun K => I &&& K != 0)).map
        fun K => (-1 : Int) *
          (if K ∈ A then (1 : Int) else 0)).sum =
      -(erdos1011CrossCount A I : Int) := by
    have h1 : (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0)).map
          fun K => (-1 : Int) *
            (if K ∈ A then (1 : Int) else 0)) =
        (((erdos1011CapUniverse 8 ell alpha).filter
          (fun K => I &&& K != 0)).map
          fun K => (0 : Int) -
            (if K ∈ A then (1 : Int) else 0)) := by
      apply List.map_congr_left
      intro K _
      ring
    rw [h1, erdos1011_sum_map_sub_int,
      hfilterCard A hAU (fun K => I &&& K != 0)]
    simp [erdos1011CrossCount]
  rcases h with rfl | rfl
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.sum_cons]
      rw [erdos1011_s8eqValuation_a hI256,
        hmapB _ _ hinter, hsumB]
      by_cases hIA : I ∈ A
      · rw [if_pos hIA]
        have hdc := hDC.1 I hIA
        change erdos1011Weight16 I ≤ erdos1011CrossCount B I at hdc
        omega
      · rw [if_neg hIA]
        omega
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨K, hK, rfl⟩
      · simp [erdos1011S8EqACode]
        omega
      · simp [erdos1011S8EqBCode]
        have := hinter K hK
        omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.sum_cons]
      rw [erdos1011_s8eqValuation_b hI256,
        hmapA _ _ hinter, hsumA]
      by_cases hIB : I ∈ B
      · rw [if_pos hIB]
        have hdc := hDC.2 I hIB
        change erdos1011Weight16 I ≤ erdos1011CrossCount A I at hdc
        omega
      · rw [if_neg hIB]
        omega
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨K, hK, rfl⟩
      · simp [erdos1011S8EqBCode]
        omega
      · simp [erdos1011S8EqACode]
        have := hinter K hK
        omega
