import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A5L5R239J229P1Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,7] ![3,4,0,1,2,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 443 = 239 ∧
      erdos1011RelabelMask 9 π 425 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,6,7] ![1,0,4,3,2,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 443 = 239 ∧
      erdos1011RelabelMask 9 π 434 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,6,7] ![0,4,3,2,1,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 445 = 239 ∧
      erdos1011RelabelMask 9 π 425 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,7] ![2,3,4,0,1,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 445 = 239 ∧
      erdos1011RelabelMask 9 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm4 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,8,6,7] ![1,2,3,4,0,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness4 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 446 = 239 ∧
      erdos1011RelabelMask 9 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm5 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,7] ![4,3,2,1,0,5,7,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness5 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 446 = 239 ∧
      erdos1011RelabelMask 9 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm6 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,6,7] ![0,1,2,3,4,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness6 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 463 = 239 ∧
      erdos1011RelabelMask 9 π 453 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm7 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,5,6,7] ![3,2,1,0,4,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness7 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 463 = 239 ∧
      erdos1011RelabelMask 9 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm8 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,7] ![2,1,0,4,3,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness8 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 471 = 239 ∧
      erdos1011RelabelMask 9 π 453 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm9 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,6,7] ![4,0,1,2,3,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness9 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 471 = 239 ∧
      erdos1011RelabelMask 9 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm10 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,6,7] ![3,4,0,1,2,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness10 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 475 = 239 ∧
      erdos1011RelabelMask 9 π 457 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm11 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,6,7] ![1,0,4,3,2,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness11 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 475 = 239 ∧
      erdos1011RelabelMask 9 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm12 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,6,7] ![0,4,3,2,1,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness12 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 477 = 239 ∧
      erdos1011RelabelMask 9 π 457 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm13 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,6,7] ![2,3,4,0,1,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness13 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 477 = 239 ∧
      erdos1011RelabelMask 9 π 468 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm14 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7] ![1,2,3,4,0,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness14 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 478 = 239 ∧
      erdos1011RelabelMask 9 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Perm15 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,6,7] ![4,3,2,1,0,6,7,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness15 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π 478 = 239 ∧
      erdos1011RelabelMask 9 π 468 = 229 := by
  refine ⟨erdos1011OrbitN41S9A5L5R239J229P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L5R239J229P1Members : List (Nat × Nat) := [(443, 425), (443, 434), (445, 425), (445, 436), (446, 426), (446, 436), (463, 453), (463, 458), (471, 453), (471, 466), (475, 457), (475, 466), (477, 457), (477, 468), (478, 458), (478, 468)]

theorem erdos1011OrbitN41S9A5L5R239J229P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A5L5R239J229P1Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 239 ∧
      erdos1011RelabelMask 9 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S9A5L5R239J229P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness0
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness1
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness2
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness3
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness4
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness5
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness6
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness7
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness8
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness9
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness10
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness11
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness12
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness13
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness14
  · subst p
    exact erdos1011OrbitN41S9A5L5R239J229P1Witness15

#print axioms erdos1011OrbitN41S9A5L5R239J229P1Witness

end ProofLab.Erdos1011N41
