import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S10A5L7Reps
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup0
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup1
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup2
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup3
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup4
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup5
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup6
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup7
import ProofLab.Erdos1011PriceN41S10A5L7BadGroup8

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7Limit (R : Nat) : Nat := 2 * (71 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceN41S10A5L7Bad : List (Nat × Nat) := erdos1011PriceN41S10A5L7BadGroup0Members ++ (erdos1011PriceN41S10A5L7BadGroup1Members ++ (erdos1011PriceN41S10A5L7BadGroup2Members ++ (erdos1011PriceN41S10A5L7BadGroup3Members ++ (erdos1011PriceN41S10A5L7BadGroup4Members ++ (erdos1011PriceN41S10A5L7BadGroup5Members ++ (erdos1011PriceN41S10A5L7BadGroup6Members ++ (erdos1011PriceN41S10A5L7BadGroup7Members ++ (erdos1011PriceN41S10A5L7BadGroup8Members))))))))

theorem erdos1011PriceN41S10A5L7BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L7Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41S10A5L7BadGroup0Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup1Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup2Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup3Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup4Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup5Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup6Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup7Witness p h
  · exact erdos1011PriceN41S10A5L7BadGroup8Witness p h

#print axioms erdos1011PriceN41S10A5L7BadWitness

end ProofLab.Erdos1011N41
