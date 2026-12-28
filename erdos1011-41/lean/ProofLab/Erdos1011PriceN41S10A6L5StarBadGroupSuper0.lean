import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup0
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup1
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup2
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup3
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup4
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup5
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup6
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup7

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroupSuper0Members : List (Nat × Nat) := erdos1011PriceN41S10A6L5StarBadGroup0Members ++ (erdos1011PriceN41S10A6L5StarBadGroup1Members ++ (erdos1011PriceN41S10A6L5StarBadGroup2Members ++ (erdos1011PriceN41S10A6L5StarBadGroup3Members ++ (erdos1011PriceN41S10A6L5StarBadGroup4Members ++ (erdos1011PriceN41S10A6L5StarBadGroup5Members ++ (erdos1011PriceN41S10A6L5StarBadGroup6Members ++ (erdos1011PriceN41S10A6L5StarBadGroup7Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroupSuper0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroupSuper0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroupSuper0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41S10A6L5StarBadGroup0Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup1Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup2Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup3Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup4Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup5Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup6Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup7Witness p h

#print axioms erdos1011PriceN41S10A6L5StarBadGroupSuper0Witness

end ProofLab.Erdos1011N41
