import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R127J101P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 127 = 127 ∧
      erdos1011RelabelMask 8 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 127 = 127 ∧
      erdos1011RelabelMask 8 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 127 = 127 ∧
      erdos1011RelabelMask 8 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 127 = 127 ∧
      erdos1011RelabelMask 8 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 127 = 127 ∧
      erdos1011RelabelMask 8 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,6] ![0,1,2,3,4,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 127 ∧
      erdos1011RelabelMask 8 π 165 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,6] ![3,4,0,1,2,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 127 ∧
      erdos1011RelabelMask 8 π 169 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,6] ![1,2,3,4,0,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 127 ∧
      erdos1011RelabelMask 8 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,6] ![4,0,1,2,3,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 127 ∧
      erdos1011RelabelMask 8 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,6] ![2,3,4,0,1,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 127 ∧
      erdos1011RelabelMask 8 π 180 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,6] ![0,1,2,3,4,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 127 ∧
      erdos1011RelabelMask 8 π 197 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,6] ![3,4,0,1,2,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 127 ∧
      erdos1011RelabelMask 8 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6] ![1,2,3,4,0,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 127 ∧
      erdos1011RelabelMask 8 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,6] ![4,0,1,2,3,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 127 ∧
      erdos1011RelabelMask 8 π 210 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Perm14 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,6] ![2,3,4,0,1,6,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness14 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 127 ∧
      erdos1011RelabelMask 8 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R127J101P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R127J101P0Members : List (Nat × Nat) := [(127, 101), (127, 105), (127, 106), (127, 114), (127, 116), (191, 165), (191, 169), (191, 170), (191, 178), (191, 180), (223, 197), (223, 201), (223, 202), (223, 210), (223, 212)]

theorem erdos1011OrbitN41FreshS8L5R127J101P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R127J101P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 127 ∧
      erdos1011RelabelMask 8 π p.2 = 101 := by
  simp only [erdos1011OrbitN41FreshS8L5R127J101P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness11
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness12
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness13
  · subst p
    exact erdos1011OrbitN41FreshS8L5R127J101P0Witness14

#print axioms erdos1011OrbitN41FreshS8L5R127J101P0Witness

end ProofLab.Erdos1011N41
