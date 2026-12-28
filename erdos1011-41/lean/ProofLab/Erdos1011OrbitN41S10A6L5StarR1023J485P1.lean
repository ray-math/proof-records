import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR1023J485P1Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,7,8] ![2,3,4,0,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR1023J485P1Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 1023 = 1023 ∧
      erdos1011RelabelMask 10 π 980 = 485 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR1023J485P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR1023J485P1Members : List (Nat × Nat) := [(1023, 980)]

theorem erdos1011OrbitN41S10A6L5StarR1023J485P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR1023J485P1Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 1023 ∧
      erdos1011RelabelMask 10 π p.2 = 485 := by
  simp only [erdos1011OrbitN41S10A6L5StarR1023J485P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR1023J485P1Witness0

#print axioms erdos1011OrbitN41S10A6L5StarR1023J485P1Witness

end ProofLab.Erdos1011N41
