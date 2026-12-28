import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A5L5R111J97P2Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,6] ![1,2,3,4,0,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 350 = 111 ∧
      erdos1011RelabelMask 9 π 322 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,5,8,6] ![4,3,2,1,0,6,8,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 350 = 111 ∧
      erdos1011RelabelMask 9 π 336 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,8,5,6] ![0,1,2,3,4,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 399 = 111 ∧
      erdos1011RelabelMask 9 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,5,6] ![3,2,1,0,4,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 399 = 111 ∧
      erdos1011RelabelMask 9 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,7,8,5,6] ![2,1,0,4,3,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 407 = 111 ∧
      erdos1011RelabelMask 9 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6] ![4,0,1,2,3,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 407 = 111 ∧
      erdos1011RelabelMask 9 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm6 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,7,8,5,6] ![1,0,4,3,2,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness6 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 411 = 111 ∧
      erdos1011RelabelMask 9 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm7 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6] ![3,4,0,1,2,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness7 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 411 = 111 ∧
      erdos1011RelabelMask 9 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm8 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,5,6] ![0,4,3,2,1,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness8 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 413 = 111 ∧
      erdos1011RelabelMask 9 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm9 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6] ![2,3,4,0,1,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness9 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 413 = 111 ∧
      erdos1011RelabelMask 9 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm10 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,8,5,6] ![1,2,3,4,0,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness10 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 414 = 111 ∧
      erdos1011RelabelMask 9 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Perm11 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,5,6] ![4,3,2,1,0,7,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness11 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 414 = 111 ∧
      erdos1011RelabelMask 9 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S9A5L5R111J97P2Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R111J97P2Members : List (Nat × Nat) := [(350, 322), (350, 336), (399, 385), (399, 392), (407, 388), (407, 400), (411, 386), (411, 392), (413, 385), (413, 388), (414, 386), (414, 400)]

theorem erdos1011OrbitN41S9A5L5R111J97P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A5L5R111J97P2Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 111 ∧
      erdos1011RelabelMask 9 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S9A5L5R111J97P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness0
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness1
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness2
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness3
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness4
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness5
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness6
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness7
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness8
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness9
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness10
  · subst p
    exact erdos1011OrbitN41S9A5L5R111J97P2Witness11

#print axioms erdos1011OrbitN41S9A5L5R111J97P2Witness

end ProofLab.Erdos1011N41
