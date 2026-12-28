import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 917 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 933 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 937 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 938 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 970 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 978 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 980 = 917 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR1023J917P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR1023J917P0Members : List (Nat × Nat) := [(1023, 917), (1023, 933), (1023, 937), (1023, 938), (1023, 970), (1023, 978), (1023, 980)]

theorem erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR1023J917P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 1023 ∧
      erdos1011RelabelMask 10 π p.2 = 917 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR1023J917P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness6

#print axioms erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness

end ProofLab.Erdos1011N41
