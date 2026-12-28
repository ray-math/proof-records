import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R237J101P1Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7] ![1,0,4,3,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,6] ![1,2,3,4,0,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,7,6] ![1,0,4,3,2,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6] ![1,2,3,4,0,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,6] ![1,0,4,3,2,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 237 ∧
      erdos1011RelabelMask 8 π 210 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R237J101P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R237J101P1Members : List (Nat × Nat) := [(250, 106), (250, 114), (250, 170), (250, 178), (250, 202), (250, 210)]

theorem erdos1011OrbitN41FreshS8L5R237J101P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R237J101P1Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 237 ∧
      erdos1011RelabelMask 8 π p.2 = 101 := by
  simp only [erdos1011OrbitN41FreshS8L5R237J101P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R237J101P1Witness5

#print axioms erdos1011OrbitN41FreshS8L5R237J101P1Witness

end ProofLab.Erdos1011N41
