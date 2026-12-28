import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A5L5R127J37P2Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,6,8,5] ![4,0,1,2,3,8,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 351 = 127 ∧
      erdos1011RelabelMask 9 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,6,8,5] ![2,3,4,0,1,8,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 351 = 127 ∧
      erdos1011RelabelMask 9 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6] ![0,1,2,3,4,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6] ![3,4,0,1,2,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6] ![1,2,3,4,0,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6] ![4,0,1,2,3,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm6 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6] ![2,3,4,0,1,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness6 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm7 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,6,5] ![0,1,2,3,4,8,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness7 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm8 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,6,5] ![3,4,0,1,2,8,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness8 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 265 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm9 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,6,5] ![1,2,3,4,0,8,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness9 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 266 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm10 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,6,5] ![4,0,1,2,3,8,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness10 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Perm11 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,6,5] ![2,3,4,0,1,8,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness11 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 415 = 127 ∧
      erdos1011RelabelMask 9 π 276 = 37 := by
  refine ⟨erdos1011OrbitN41S9A5L5R127J37P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R127J37P2Members : List (Nat × Nat) := [(351, 274), (351, 276), (415, 133), (415, 137), (415, 138), (415, 146), (415, 148), (415, 261), (415, 265), (415, 266), (415, 274), (415, 276)]

theorem erdos1011OrbitN41S9A5L5R127J37P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A5L5R127J37P2Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 127 ∧
      erdos1011RelabelMask 9 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S9A5L5R127J37P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness0
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness1
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness2
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness3
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness4
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness5
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness6
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness7
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness8
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness9
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness10
  · subst p
    exact erdos1011OrbitN41S9A5L5R127J37P2Witness11

#print axioms erdos1011OrbitN41S9A5L5R127J37P2Witness

end ProofLab.Erdos1011N41
