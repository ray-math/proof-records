import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R61J5P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 47 = 61 ∧
      erdos1011RelabelMask 8 π 9 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 55 = 61 ∧
      erdos1011RelabelMask 8 π 20 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 59 = 61 ∧
      erdos1011RelabelMask 8 π 10 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 61 = 61 ∧
      erdos1011RelabelMask 8 π 5 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 62 = 61 ∧
      erdos1011RelabelMask 8 π 18 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,5,7] ![3,4,0,1,2,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 79 = 61 ∧
      erdos1011RelabelMask 8 π 9 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,5,7] ![2,3,4,0,1,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 87 = 61 ∧
      erdos1011RelabelMask 8 π 20 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,5,7] ![1,2,3,4,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 91 = 61 ∧
      erdos1011RelabelMask 8 π 10 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,5,7] ![0,1,2,3,4,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 93 = 61 ∧
      erdos1011RelabelMask 8 π 5 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,5,7] ![4,0,1,2,3,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 94 = 61 ∧
      erdos1011RelabelMask 8 π 18 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,7,5] ![3,4,0,1,2,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 143 = 61 ∧
      erdos1011RelabelMask 8 π 9 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,7,5] ![2,3,4,0,1,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 151 = 61 ∧
      erdos1011RelabelMask 8 π 20 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,7,5] ![1,2,3,4,0,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 155 = 61 ∧
      erdos1011RelabelMask 8 π 10 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,7,5] ![0,1,2,3,4,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 157 = 61 ∧
      erdos1011RelabelMask 8 π 5 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Perm14 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,7,5] ![4,0,1,2,3,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness14 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 158 = 61 ∧
      erdos1011RelabelMask 8 π 18 = 5 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R61J5P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R61J5P0Members : List (Nat × Nat) := [(47, 9), (55, 20), (59, 10), (61, 5), (62, 18), (79, 9), (87, 20), (91, 10), (93, 5), (94, 18), (143, 9), (151, 20), (155, 10), (157, 5), (158, 18)]

theorem erdos1011OrbitN41FreshS8L5R61J5P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R61J5P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 61 ∧
      erdos1011RelabelMask 8 π p.2 = 5 := by
  simp only [erdos1011OrbitN41FreshS8L5R61J5P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness11
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness12
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness13
  · subst p
    exact erdos1011OrbitN41FreshS8L5R61J5P0Witness14

#print axioms erdos1011OrbitN41FreshS8L5R61J5P0Witness

end ProofLab.Erdos1011N41
