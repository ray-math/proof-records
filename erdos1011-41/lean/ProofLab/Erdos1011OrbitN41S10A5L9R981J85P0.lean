import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L9R981J85P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,7,8,0,1,2,3,4,5,9] ![3,4,5,6,7,8,0,1,2,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 687 = 981 ∧
      erdos1011RelabelMask 10 π 169 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,7,8,0,1,2,3,9] ![5,6,7,8,0,1,2,3,4,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 701 = 981 ∧
      erdos1011RelabelMask 10 π 165 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,7,8,0,1,9] ![7,8,0,1,2,3,4,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 757 = 981 ∧
      erdos1011RelabelMask 10 π 149 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![7,8,0,1,2,3,4,5,6,9] ![2,3,4,5,6,7,8,0,1,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 981 ∧
      erdos1011RelabelMask 10 π 340 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,7,8,0,1,2,3,4,9] ![4,5,6,7,8,0,1,2,3,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 981 ∧
      erdos1011RelabelMask 10 π 338 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,7,8,0,1,2,9] ![6,7,8,0,1,2,3,4,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 890 = 981 ∧
      erdos1011RelabelMask 10 π 330 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![8,0,1,2,3,4,5,6,7,9] ![1,2,3,4,5,6,7,8,0,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 939 = 981 ∧
      erdos1011RelabelMask 10 π 170 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 981 = 981 ∧
      erdos1011RelabelMask 10 π 85 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,7,8,0,9] ![8,0,1,2,3,4,5,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1002 = 981 ∧
      erdos1011RelabelMask 10 π 298 = 85 := by
  refine ⟨erdos1011OrbitN41S10A5L9R981J85P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L9R981J85P0Members : List (Nat × Nat) := [(687, 169), (701, 165), (757, 149), (855, 340), (862, 338), (890, 330), (939, 170), (981, 85), (1002, 298)]

theorem erdos1011OrbitN41S10A5L9R981J85P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L9R981J85P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 981 ∧
      erdos1011RelabelMask 10 π p.2 = 85 := by
  simp only [erdos1011OrbitN41S10A5L9R981J85P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L9R981J85P0Witness8

#print axioms erdos1011OrbitN41S10A5L9R981J85P0Witness

end ProofLab.Erdos1011N41
