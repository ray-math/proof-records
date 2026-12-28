import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S10A5L9Reps
import ProofLab.Erdos1011PriceN41S10A5L9BadGroup0
import ProofLab.Erdos1011PriceN41S10A5L9BadGroup1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L9Limit (R : Nat) : Nat := 2 * (71 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceN41S10A5L9Bad : List (Nat × Nat) := erdos1011PriceN41S10A5L9BadGroup0Members ++ (erdos1011PriceN41S10A5L9BadGroup1Members)

theorem erdos1011PriceN41S10A5L9BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L9Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L9Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L9Bad,List.mem_append] at h
  rcases h with h | h
  · exact erdos1011PriceN41S10A5L9BadGroup0Witness p h
  · exact erdos1011PriceN41S10A5L9BadGroup1Witness p h

#print axioms erdos1011PriceN41S10A5L9BadWitness

end ProofLab.Erdos1011N41
