import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41FreshS8L7Reps
import ProofLab.Erdos1011PriceN41FreshS8L7BadGroup0
import ProofLab.Erdos1011PriceN41FreshS8L7BadGroup1
import ProofLab.Erdos1011PriceN41FreshS8L7BadGroup2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7Limit (R : Nat) : Nat := 2 * (39 - 13) + (if R = 255 then 1 else 3)
def erdos1011PriceN41FreshS8L7Bad : List (Nat × Nat) := erdos1011PriceN41FreshS8L7BadGroup0Members ++ (erdos1011PriceN41FreshS8L7BadGroup1Members ++ (erdos1011PriceN41FreshS8L7BadGroup2Members))

theorem erdos1011PriceN41FreshS8L7BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L7Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L7Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L7Bad,List.mem_append] at h
  rcases h with h | h | h
  · exact erdos1011PriceN41FreshS8L7BadGroup0Witness p h
  · exact erdos1011PriceN41FreshS8L7BadGroup1Witness p h
  · exact erdos1011PriceN41FreshS8L7BadGroup2Witness p h

#print axioms erdos1011PriceN41FreshS8L7BadWitness

end ProofLab.Erdos1011N41
