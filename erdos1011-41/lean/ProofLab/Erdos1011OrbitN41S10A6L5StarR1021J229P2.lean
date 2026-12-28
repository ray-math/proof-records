import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR1021J229P2Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1021J229P2Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1022 = 1021 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1021J229P2Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1021J229P2Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1021J229P2Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1022 = 1021 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1021J229P2Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1021J229P2Members : List (Nat × Nat) := [(1022, 850), (1022, 914)]

theorem erdos1011OrbitN41S10A6L5StarR1021J229P2Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR1021J229P2Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 1021 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR1021J229P2Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1021J229P2Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1021J229P2Witness1

#print axioms erdos1011OrbitN41S10A6L5StarR1021J229P2Witness

end ProofLab.Erdos1011N41
