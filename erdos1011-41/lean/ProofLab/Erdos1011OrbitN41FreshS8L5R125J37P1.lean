import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R125J37P1Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6] ![1,2,3,4,0,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 125 ∧
      erdos1011RelabelMask 8 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,6,5] ![1,2,3,4,0,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 125 ∧
      erdos1011RelabelMask 8 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,6] ![0,1,2,3,4,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 125 ∧
      erdos1011RelabelMask 8 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,6,5] ![0,1,2,3,4,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 125 ∧
      erdos1011RelabelMask 8 π 133 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,6] ![4,0,1,2,3,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 125 ∧
      erdos1011RelabelMask 8 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,6,5] ![4,0,1,2,3,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 125 ∧
      erdos1011RelabelMask 8 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R125J37P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R125J37P1Members : List (Nat × Nat) := [(219, 74), (219, 138), (221, 69), (221, 133), (222, 82), (222, 146)]

theorem erdos1011OrbitN41FreshS8L5R125J37P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R125J37P1Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 125 ∧
      erdos1011RelabelMask 8 π p.2 = 37 := by
  simp only [erdos1011OrbitN41FreshS8L5R125J37P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R125J37P1Witness5

#print axioms erdos1011OrbitN41FreshS8L5R125J37P1Witness

end ProofLab.Erdos1011N41
