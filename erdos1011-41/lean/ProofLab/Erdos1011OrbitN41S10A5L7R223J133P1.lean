import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L7R223J133P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,7,9] ![3,4,5,6,0,1,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 223 ∧
      erdos1011RelabelMask 10 π 296 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,7,9] ![6,5,4,3,2,1,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 381 = 223 ∧
      erdos1011RelabelMask 10 π 336 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,7,9] ![2,3,4,5,6,0,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 223 ∧
      erdos1011RelabelMask 10 π 276 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,7,9] ![5,4,3,2,1,0,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 382 = 223 ∧
      erdos1011RelabelMask 10 π 296 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,9,7] ![1,2,3,4,5,6,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 223 ∧
      erdos1011RelabelMask 10 π 522 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,8,9,7] ![4,3,2,1,0,6,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 575 = 223 ∧
      erdos1011RelabelMask 10 π 532 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 223 ∧
      erdos1011RelabelMask 10 π 517 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,8,9,7] ![3,2,1,0,6,5,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 607 = 223 ∧
      erdos1011RelabelMask 10 π 522 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,8,9,7] ![2,1,0,6,5,4,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 223 ∧
      erdos1011RelabelMask 10 π 517 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,9,7] ![6,0,1,2,3,4,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 623 = 223 ∧
      erdos1011RelabelMask 10 π 578 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,9,7] ![5,6,0,1,2,3,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 223 ∧
      erdos1011RelabelMask 10 π 545 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,8,9,7] ![1,0,6,5,4,3,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 631 = 223 ∧
      erdos1011RelabelMask 10 π 578 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,8,9,7] ![0,6,5,4,3,2,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 223 ∧
      erdos1011RelabelMask 10 π 545 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,9,7] ![4,5,6,0,1,2,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 635 = 223 ∧
      erdos1011RelabelMask 10 π 592 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,9,7] ![3,4,5,6,0,1,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 223 ∧
      erdos1011RelabelMask 10 π 552 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,9,7] ![6,5,4,3,2,1,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 637 = 223 ∧
      erdos1011RelabelMask 10 π 592 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,9,7] ![2,3,4,5,6,0,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 223 ∧
      erdos1011RelabelMask 10 π 532 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,9,7] ![5,4,3,2,1,0,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 638 = 223 ∧
      erdos1011RelabelMask 10 π 552 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R223J133P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R223J133P1Members : List (Nat × Nat) := [(381, 296), (381, 336), (382, 276), (382, 296), (575, 522), (575, 532), (607, 517), (607, 522), (623, 517), (623, 578), (631, 545), (631, 578), (635, 545), (635, 592), (637, 552), (637, 592), (638, 532), (638, 552)]

theorem erdos1011OrbitN41S10A5L7R223J133P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L7R223J133P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 223 ∧
      erdos1011RelabelMask 10 π p.2 = 133 := by
  simp only [erdos1011OrbitN41S10A5L7R223J133P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L7R223J133P1Witness17

#print axioms erdos1011OrbitN41S10A5L7R223J133P1Witness

end ProofLab.Erdos1011N41
