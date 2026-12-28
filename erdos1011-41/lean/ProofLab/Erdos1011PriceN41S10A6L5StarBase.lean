import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroupSuper0
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroupSuper1
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroupSuper2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarLimit (R : Nat) : Nat := 2 * (71 - 19) + (if R = 1023 then 1 else 3)
def erdos1011PriceN41S10A6L5StarBad : List (Nat × Nat) := erdos1011PriceN41S10A6L5StarBadGroupSuper0Members ++ (erdos1011PriceN41S10A6L5StarBadGroupSuper1Members ++ (erdos1011PriceN41S10A6L5StarBadGroupSuper2Members))

theorem erdos1011PriceN41S10A6L5StarBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBad,List.mem_append] at h
  rcases h with h | h | h
  · exact erdos1011PriceN41S10A6L5StarBadGroupSuper0Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroupSuper1Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroupSuper2Witness p h

#print axioms erdos1011PriceN41S10A6L5StarBadWitness

end ProofLab.Erdos1011N41
