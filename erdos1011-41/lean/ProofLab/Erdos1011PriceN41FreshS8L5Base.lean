import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup0
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup1
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup2
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup3
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup4
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup5
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup6
import ProofLab.Erdos1011PriceN41FreshS8L5BadGroup7

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5Limit (R : Nat) : Nat := 2 * (39 - 13) + (if R = 255 then 1 else 3)
def erdos1011PriceN41FreshS8L5Bad : List (Nat × Nat) := erdos1011PriceN41FreshS8L5BadGroup0Members ++ (erdos1011PriceN41FreshS8L5BadGroup1Members ++ (erdos1011PriceN41FreshS8L5BadGroup2Members ++ (erdos1011PriceN41FreshS8L5BadGroup3Members ++ (erdos1011PriceN41FreshS8L5BadGroup4Members ++ (erdos1011PriceN41FreshS8L5BadGroup5Members ++ (erdos1011PriceN41FreshS8L5BadGroup6Members ++ (erdos1011PriceN41FreshS8L5BadGroup7Members)))))))

theorem erdos1011PriceN41FreshS8L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41FreshS8L5BadGroup0Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup1Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup2Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup3Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup4Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup5Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup6Witness p h
  · exact erdos1011PriceN41FreshS8L5BadGroup7Witness p h

#print axioms erdos1011PriceN41FreshS8L5BadWitness

end ProofLab.Erdos1011N41
