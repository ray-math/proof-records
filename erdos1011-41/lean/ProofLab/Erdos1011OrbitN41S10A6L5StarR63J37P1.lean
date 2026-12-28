import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR63J37P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,7,8,9,5] ![2,3,4,0,1,9,5,6,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR63J37P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 543 = 63 ∧
      erdos1011RelabelMask 10 π 532 = 37 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR63J37P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR63J37P1Members : List (Nat × Nat) := [(543, 532)]

theorem erdos1011OrbitN41S10A6L5StarR63J37P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR63J37P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 63 ∧
      erdos1011RelabelMask 10 π p.2 = 37 := by
  simp only [erdos1011OrbitN41S10A6L5StarR63J37P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR63J37P1Witness0

#print axioms erdos1011OrbitN41S10A6L5StarR63J37P1Witness

end ProofLab.Erdos1011N41
