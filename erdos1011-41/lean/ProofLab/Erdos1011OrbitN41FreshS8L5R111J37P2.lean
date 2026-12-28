import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R111J37P2Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,6] ![3,4,0,1,2,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 111 ∧
      erdos1011RelabelMask 8 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,5,6] ![1,0,4,3,2,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 111 ∧
      erdos1011RelabelMask 8 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,6,5] ![3,4,0,1,2,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 111 ∧
      erdos1011RelabelMask 8 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,6,5] ![1,0,4,3,2,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 219 = 111 ∧
      erdos1011RelabelMask 8 π 146 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,5,6] ![0,4,3,2,1,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 111 ∧
      erdos1011RelabelMask 8 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,6] ![2,3,4,0,1,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 111 ∧
      erdos1011RelabelMask 8 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,6,5] ![0,4,3,2,1,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 111 ∧
      erdos1011RelabelMask 8 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,6,5] ![2,3,4,0,1,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 221 = 111 ∧
      erdos1011RelabelMask 8 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6] ![1,2,3,4,0,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 111 ∧
      erdos1011RelabelMask 8 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,6] ![4,3,2,1,0,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 111 ∧
      erdos1011RelabelMask 8 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,6,5] ![1,2,3,4,0,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 111 ∧
      erdos1011RelabelMask 8 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,6,5] ![4,3,2,1,0,7,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 111 ∧
      erdos1011RelabelMask 8 π 148 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R111J37P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R111J37P2Members : List (Nat × Nat) := [(219, 73), (219, 82), (219, 137), (219, 146), (221, 73), (221, 84), (221, 137), (221, 148), (222, 74), (222, 84), (222, 138), (222, 148)]

theorem erdos1011OrbitN41FreshS8L5R111J37P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R111J37P2Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 111 ∧
      erdos1011RelabelMask 8 π p.2 = 37 := by
  simp only [erdos1011OrbitN41FreshS8L5R111J37P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L5R111J37P2Witness11

#print axioms erdos1011OrbitN41FreshS8L5R111J37P2Witness

end ProofLab.Erdos1011N41
