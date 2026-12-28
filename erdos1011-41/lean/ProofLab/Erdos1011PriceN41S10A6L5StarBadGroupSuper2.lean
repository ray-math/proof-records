import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup16
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup17
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup18
import ProofLab.Erdos1011PriceN41S10A6L5StarBadGroup19

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroupSuper2Members : List (Nat × Nat) := erdos1011PriceN41S10A6L5StarBadGroup16Members ++ (erdos1011PriceN41S10A6L5StarBadGroup17Members ++ (erdos1011PriceN41S10A6L5StarBadGroup18Members ++ (erdos1011PriceN41S10A6L5StarBadGroup19Members)))

theorem erdos1011PriceN41S10A6L5StarBadGroupSuper2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroupSuper2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroupSuper2Members,List.mem_append] at h
  rcases h with h | h | h | h
  · exact erdos1011PriceN41S10A6L5StarBadGroup16Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup17Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup18Witness p h
  · exact erdos1011PriceN41S10A6L5StarBadGroup19Witness p h

#print axioms erdos1011PriceN41S10A6L5StarBadGroupSuper2Witness

end ProofLab.Erdos1011N41
