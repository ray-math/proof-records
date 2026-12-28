import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S9A4L5Reps
import ProofLab.Erdos1011PriceN41S9A4L5BadGroup0
import ProofLab.Erdos1011PriceN41S9A4L5BadGroup1
import ProofLab.Erdos1011PriceN41S9A4L5BadGroup2
import ProofLab.Erdos1011PriceN41S9A4L5BadGroup3
import ProofLab.Erdos1011PriceN41S9A4L5BadGroup4

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L5Limit (R : Nat) : Nat := 2 * (55 - 17) + (if R = 511 then 1 else 3)
def erdos1011PriceN41S9A4L5Bad : List (Nat × Nat) := erdos1011PriceN41S9A4L5BadGroup0Members ++ (erdos1011PriceN41S9A4L5BadGroup1Members ++ (erdos1011PriceN41S9A4L5BadGroup2Members ++ (erdos1011PriceN41S9A4L5BadGroup3Members ++ (erdos1011PriceN41S9A4L5BadGroup4Members))))

theorem erdos1011PriceN41S9A4L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A4L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A4L5Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A4L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact erdos1011PriceN41S9A4L5BadGroup0Witness p h
  · exact erdos1011PriceN41S9A4L5BadGroup1Witness p h
  · exact erdos1011PriceN41S9A4L5BadGroup2Witness p h
  · exact erdos1011PriceN41S9A4L5BadGroup3Witness p h
  · exact erdos1011PriceN41S9A4L5BadGroup4Witness p h

#print axioms erdos1011PriceN41S9A4L5BadWitness

end ProofLab.Erdos1011N41
