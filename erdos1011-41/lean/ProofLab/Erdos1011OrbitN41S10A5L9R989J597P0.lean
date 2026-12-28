import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L9R989J597P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 751 = 989 ∧
      erdos1011RelabelMask 10 π 681 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,7,8,0,1,9] ![7,8,0,1,2,3,4,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 759 = 989 ∧
      erdos1011RelabelMask 10 π 661 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 887 = 989 ∧
      erdos1011RelabelMask 10 π 852 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,7,8,0,1,2,9] ![6,7,8,0,1,2,3,4,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 891 = 989 ∧
      erdos1011RelabelMask 10 π 842 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 955 = 989 ∧
      erdos1011RelabelMask 10 π 682 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3,9] ![5,6,7,8,0,1,2,3,4,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 989 ∧
      erdos1011RelabelMask 10 π 677 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 989 ∧
      erdos1011RelabelMask 10 π 597 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4,9] ![4,5,6,7,8,0,1,2,3,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 990 = 989 ∧
      erdos1011RelabelMask 10 π 850 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,7,8,0,9] ![8,0,1,2,3,4,5,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1006 = 989 ∧
      erdos1011RelabelMask 10 π 810 = 597 := by
  refine ⟨erdos1011OrbitN41S10A5L9R989J597P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R989J597P0Members : List (Nat × Nat) := [(751, 681), (759, 661), (887, 852), (891, 842), (955, 682), (957, 677), (989, 597), (990, 850), (1006, 810)]

theorem erdos1011OrbitN41S10A5L9R989J597P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L9R989J597P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 989 ∧
      erdos1011RelabelMask 10 π p.2 = 597 := by
  simp only [erdos1011OrbitN41S10A5L9R989J597P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L9R989J597P0Witness8

#print axioms erdos1011OrbitN41S10A5L9R989J597P0Witness

end ProofLab.Erdos1011N41
