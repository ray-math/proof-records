import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011PriceN41S10A5L5BadGroupSuper0
import ProofLab.Erdos1011PriceN41S10A5L5BadGroupSuper1
import ProofLab.Erdos1011PriceN41S10A5L5BadGroupSuper2
import ProofLab.Erdos1011PriceN41S10A5L5BadGroupSuper3

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5Limit (R : Nat) : Nat := 2 * (71 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceN41S10A5L5Bad : List (Nat × Nat) := erdos1011PriceN41S10A5L5BadGroupSuper0Members ++ (erdos1011PriceN41S10A5L5BadGroupSuper1Members ++ (erdos1011PriceN41S10A5L5BadGroupSuper2Members ++ (erdos1011PriceN41S10A5L5BadGroupSuper3Members)))

theorem erdos1011PriceN41S10A5L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5Bad,List.mem_append] at h
  rcases h with h | h | h | h
  · exact erdos1011PriceN41S10A5L5BadGroupSuper0Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroupSuper1Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroupSuper2Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroupSuper3Witness p h

#print axioms erdos1011PriceN41S10A5L5BadWitness

end ProofLab.Erdos1011N41
