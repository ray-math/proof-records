import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,7,8] ![4,0,1,2,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 990 = 509 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,8,7] ![4,0,1,2,3,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 990 = 509 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,8,6,7] ![4,0,1,2,3,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 990 = 509 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,8,5,6,7] ![4,0,1,2,3,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 990 = 509 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A7L5EdgeR509J229P4Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A7L5EdgeR509J229P4Members : List (Nat × Nat) := [(990, 466), (990, 722), (990, 850), (990, 914)]

theorem erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A7L5EdgeR509J229P4Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 509 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A7L5EdgeR509J229P4Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness0
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness1
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness2
  · subst p
    exact erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness3

#print axioms erdos1011OrbitN41S10A7L5EdgeR509J229P4Witness

end ProofLab.Erdos1011N41
