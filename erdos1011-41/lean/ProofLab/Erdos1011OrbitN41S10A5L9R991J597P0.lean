import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L9R991J597P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,7,6,5,9] ![4,3,2,1,0,8,7,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 767 = 991 ∧
      erdos1011RelabelMask 10 π 661 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 767 = 991 ∧
      erdos1011RelabelMask 10 π 681 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,8,7,6,5,4,9] ![3,2,1,0,8,7,6,5,4,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 895 = 991 ∧
      erdos1011RelabelMask 10 π 842 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 895 = 991 ∧
      erdos1011RelabelMask 10 π 852 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,8,7,6,5,4,3,9] ![2,1,0,8,7,6,5,4,3,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 959 = 991 ∧
      erdos1011RelabelMask 10 π 677 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 959 = 991 ∧
      erdos1011RelabelMask 10 π 682 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 991 = 991 ∧
      erdos1011RelabelMask 10 π 597 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,8,7,6,5,4,3,2,9] ![1,0,8,7,6,5,4,3,2,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 991 = 991 ∧
      erdos1011RelabelMask 10 π 850 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,8,7,6,5,4,3,2,1,9] ![0,8,7,6,5,4,3,2,1,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1007 = 991 ∧
      erdos1011RelabelMask 10 π 681 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,7,8,0,9] ![8,0,1,2,3,4,5,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1007 = 991 ∧
      erdos1011RelabelMask 10 π 810 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,7,8,0,1,9] ![7,8,0,1,2,3,4,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1015 = 991 ∧
      erdos1011RelabelMask 10 π 661 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![8,7,6,5,4,3,2,1,0,9] ![8,7,6,5,4,3,2,1,0,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1015 = 991 ∧
      erdos1011RelabelMask 10 π 852 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![7,6,5,4,3,2,1,0,8,9] ![7,6,5,4,3,2,1,0,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1019 = 991 ∧
      erdos1011RelabelMask 10 π 682 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,7,8,0,1,2,9] ![6,7,8,0,1,2,3,4,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1019 = 991 ∧
      erdos1011RelabelMask 10 π 842 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,7,9] ![6,5,4,3,2,1,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1021 = 991 ∧
      erdos1011RelabelMask 10 π 597 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3,9] ![5,6,7,8,0,1,2,3,4,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1021 = 991 ∧
      erdos1011RelabelMask 10 π 677 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,8,7,6,9] ![5,4,3,2,1,0,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1022 = 991 ∧
      erdos1011RelabelMask 10 π 810 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4,9] ![4,5,6,7,8,0,1,2,3,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1022 = 991 ∧
      erdos1011RelabelMask 10 π 850 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R991J597P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R991J597P0Members : List (Nat × Nat) := [(767, 661), (767, 681), (895, 842), (895, 852), (959, 677), (959, 682), (991, 597), (991, 850), (1007, 681), (1007, 810), (1015, 661), (1015, 852), (1019, 682), (1019, 842), (1021, 597), (1021, 677), (1022, 810), (1022, 850)]

theorem erdos1011OrbitN41S10A5L9R991J597P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L9R991J597P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 991 ∧
      erdos1011RelabelMask 10 π p.2 = 597 := by
  simp only [erdos1011OrbitN41S10A5L9R991J597P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L9R991J597P0Witness17

#print axioms erdos1011OrbitN41S10A5L9R991J597P0Witness

end ProofLab.Erdos1011N41
