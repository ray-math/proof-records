import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R253J37P6Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,6,7] ![0,1,2,3,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 253 ∧
      erdos1011RelabelMask 10 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,6,5,7] ![0,1,2,3,4,8,7,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 253 ∧
      erdos1011RelabelMask 10 π 261 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,6,7,5] ![0,1,2,3,4,9,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 253 ∧
      erdos1011RelabelMask 10 π 517 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 253 ∧
      erdos1011RelabelMask 10 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,6,5,7] ![4,0,1,2,3,8,7,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 253 ∧
      erdos1011RelabelMask 10 π 274 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,6,7,5] ![4,0,1,2,3,9,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 253 ∧
      erdos1011RelabelMask 10 π 530 = 37 := by
  refine ⟨erdos1011OrbitN41S10A5L5R253J37P6Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R253J37P6Members : List (Nat × Nat) := [(925, 133), (925, 261), (925, 517), (926, 146), (926, 274), (926, 530)]

theorem erdos1011OrbitN41S10A5L5R253J37P6Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R253J37P6Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A5L5R253J37P6Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R253J37P6Witness5

#print axioms erdos1011OrbitN41S10A5L5R253J37P6Witness

end ProofLab.Erdos1011N41
