import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S9A6L5EdgeReps
import ProofLab.Erdos1011PriceN41S9A6L5EdgeBadGroup0
import ProofLab.Erdos1011PriceN41S9A6L5EdgeBadGroup1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A6L5EdgeLimit (R : Nat) : Nat := 2 * (55 - 13) + (if R = 511 then 1 else 3)
def erdos1011PriceN41S9A6L5EdgeBad : List (Nat × Nat) := erdos1011PriceN41S9A6L5EdgeBadGroup0Members ++ (erdos1011PriceN41S9A6L5EdgeBadGroup1Members)

theorem erdos1011PriceN41S9A6L5EdgeBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A6L5EdgeBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A6L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A6L5EdgeBad,List.mem_append] at h
  rcases h with h | h
  · exact erdos1011PriceN41S9A6L5EdgeBadGroup0Witness p h
  · exact erdos1011PriceN41S9A6L5EdgeBadGroup1Witness p h

#print axioms erdos1011PriceN41S9A6L5EdgeBadWitness

end ProofLab.Erdos1011N41
