import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceS10A6L7EdgeReps
import ProofLab.Erdos1011PriceS10A6L7EdgeBadGroup0
import ProofLab.Erdos1011PriceS10A6L7EdgeBadGroup1

def erdos1011PriceS10A6L7EdgeLimit (R : Nat) : Nat := 2 * (73 - 19) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A6L7EdgeBad : List (Nat × Nat) := erdos1011PriceS10A6L7EdgeBadGroup0Members ++ (erdos1011PriceS10A6L7EdgeBadGroup1Members)

theorem erdos1011PriceS10A6L7EdgeBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L7EdgeBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L7EdgeBad,List.mem_append] at h
  rcases h with h | h
  · exact erdos1011PriceS10A6L7EdgeBadGroup0Witness p h
  · exact erdos1011PriceS10A6L7EdgeBadGroup1Witness p h

#print axioms erdos1011PriceS10A6L7EdgeBadWitness
