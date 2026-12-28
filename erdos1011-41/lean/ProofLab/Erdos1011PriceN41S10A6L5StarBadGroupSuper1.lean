import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup8
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup9
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup10
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup11
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup12
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup13
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup14
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup15

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroupSuper1Members : List (Nat × Nat) := erdos1011PriceN41S10A6L5StarBadGroup8Members ++ (erdos1011PriceN41S10A6L5StarBadGroup9Members ++ (erdos1011PriceN41S10A6L5StarBadGroup10Members ++ (erdos1011PriceN41S10A6L5StarBadGroup11Members ++ (erdos1011PriceN41S10A6L5StarBadGroup12Members ++ (erdos1011PriceN41S10A6L5StarBadGroup13Members ++ (erdos1011PriceN41S10A6L5StarBadGroup14Members ++ (erdos1011PriceN41S10A6L5StarBadGroup15Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroupSuper1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroupSuper1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroupSuper1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41S10A6L5StarBadGroup8Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup9Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup10Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup11Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup12Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup13Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup14Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup15Witness p h

#print axioms erdos1011PriceN41S10A6L5StarBadGroupSuper1Witness

end ProofLab.Erdos1011N41
