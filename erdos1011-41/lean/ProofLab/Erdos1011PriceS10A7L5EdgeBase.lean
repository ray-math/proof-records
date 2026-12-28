import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceS10A7L5EdgeReps
import ProofLab.Erdos1011PriceS10A7L5EdgeBadGroup0
import ProofLab.Erdos1011PriceS10A7L5EdgeBadGroup1

def erdos1011PriceS10A7L5EdgeLimit (R : Nat) : Nat := 2 * (73 - 15) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A7L5EdgeBad : List (Nat × Nat) := erdos1011PriceS10A7L5EdgeBadGroup0Members ++ (erdos1011PriceS10A7L5EdgeBadGroup1Members)

theorem erdos1011PriceS10A7L5EdgeBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A7L5EdgeBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A7L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A7L5EdgeBad,List.mem_append] at h
  rcases h with h | h
  · exact erdos1011PriceS10A7L5EdgeBadGroup0Witness p h
  · exact erdos1011PriceS10A7L5EdgeBadGroup1Witness p h

#print axioms erdos1011PriceS10A7L5EdgeBadWitness
