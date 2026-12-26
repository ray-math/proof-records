import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Ak
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hAind : ∀ I ∈ A, erdos1011LPKilled 8 ell E I = 0)
    (hBind : ∀ I ∈ B, erdos1011LPKilled 8 ell E I = 0)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupAk ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  unfold erdos1011S8EqGroupAk at h
  dsimp only at h
  obtain ⟨I, hI, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have hI256 := huniv I hI
  rcases h with rfl | rfl
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_a hI256,
        erdos1011_s8eqValuation_killed (by omega)]
      by_cases hIA : I ∈ A
      · rw [if_pos hIA, hAind I hIA]
        norm_num
      · rw [if_neg hIA]
        have := erdos1011_killed_le_one 8 ell E I
        omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [erdos1011S8EqACode] <;> omega
  · constructor
    · apply erdos1011_row_satisfies_hi
      unfold erdos1011RowSum
      simp only [List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      rw [erdos1011_s8eqValuation_b hI256,
        erdos1011_s8eqValuation_killed (by omega)]
      by_cases hIB : I ∈ B
      · rw [if_pos hIB, hBind I hIB]
        norm_num
      · rw [if_neg hIB]
        have := erdos1011_killed_le_one 8 ell E I
        omega
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [erdos1011S8EqBCode] <;> omega
