import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,9,8] ![0,6,5,4,3,2,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 765 = 447 ∧
      erdos1011RelabelMask 10 π 681 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,9,8] ![2,3,4,5,6,0,1,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 765 = 447 ∧
      erdos1011RelabelMask 10 π 724 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,9,8] ![1,2,3,4,5,6,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 766 = 447 ∧
      erdos1011RelabelMask 10 π 682 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,9,8] ![6,5,4,3,2,1,0,7,9,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 766 = 447 ∧
      erdos1011RelabelMask 10 π 724 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,9,7,8] ![0,1,2,3,4,5,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 831 = 447 ∧
      erdos1011RelabelMask 10 π 789 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,9,7,8] ![5,4,3,2,1,0,6,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 831 = 447 ∧
      erdos1011RelabelMask 10 π 810 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,9,7,8] ![4,3,2,1,0,6,5,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 863 = 447 ∧
      erdos1011RelabelMask 10 π 789 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,9,7,8] ![6,0,1,2,3,4,5,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 863 = 447 ∧
      erdos1011RelabelMask 10 π 842 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,9,7,8] ![5,6,0,1,2,3,4,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 879 = 447 ∧
      erdos1011RelabelMask 10 π 805 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,9,7,8] ![3,2,1,0,6,5,4,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 879 = 447 ∧
      erdos1011RelabelMask 10 π 842 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,9,7,8] ![2,1,0,6,5,4,3,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 887 = 447 ∧
      erdos1011RelabelMask 10 π 805 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,9,7,8] ![4,5,6,0,1,2,3,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 887 = 447 ∧
      erdos1011RelabelMask 10 π 850 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,9,7,8] ![3,4,5,6,0,1,2,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 447 ∧
      erdos1011RelabelMask 10 π 809 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,9,7,8] ![1,0,6,5,4,3,2,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 447 ∧
      erdos1011RelabelMask 10 π 850 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,9,7,8] ![0,6,5,4,3,2,1,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 447 ∧
      erdos1011RelabelMask 10 π 809 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,9,7,8] ![2,3,4,5,6,0,1,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 893 = 447 ∧
      erdos1011RelabelMask 10 π 852 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,9,7,8] ![1,2,3,4,5,6,0,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 447 ∧
      erdos1011RelabelMask 10 π 810 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,9,7,8] ![6,5,4,3,2,1,0,8,9,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 894 = 447 ∧
      erdos1011RelabelMask 10 π 852 = 405 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR447J405P1Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR447J405P1Members : List (Nat × Nat) := [(765, 681), (765, 724), (766, 682), (766, 724), (831, 789), (831, 810), (863, 789), (863, 842), (879, 805), (879, 842), (887, 805), (887, 850), (891, 809), (891, 850), (893, 809), (893, 852), (894, 810), (894, 852)]

theorem erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR447J405P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 447 ∧
      erdos1011RelabelMask 10 π p.2 = 405 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR447J405P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness17

#print axioms erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness

end ProofLab.Erdos1011N41
