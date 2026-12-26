import ProofLab.Erdos1011S8EqSemanticAux
import ProofLab.Erdos1011S8EqSemanticGroups

theorem erdos1011_s8eqValuation_satisfies_rows_Psub
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hPA : P ⊆ A)
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011S8EqGroupPsub ell alpha allow R J W smax,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r h
  have huniv : ∀ I ∈ erdos1011CapUniverse 8 ell alpha, I < 256 := by
    intro I hI
    have h := (erdos1011_mem_capUniverse hI).1
    omega
  unfold erdos1011S8EqGroupPsub at h
  dsimp only at h
  obtain ⟨I, hI, rfl⟩ := List.mem_map.mp h
  have hI256 := huniv I hI
  constructor
  · apply erdos1011_row_satisfies_hi
    unfold erdos1011RowSum
    simp only [List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [erdos1011_s8eqValuation_p hI256,
      erdos1011_s8eqValuation_a hI256]
    by_cases hIP : I ∈ P
    · rw [if_pos hIP, if_pos (hPA hIP)]
      norm_num
    · rw [if_neg hIP]
      split <;> omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp [erdos1011S8EqPCode, erdos1011S8EqACode] <;> omega
