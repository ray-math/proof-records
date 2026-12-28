import ProofLab.Erdos1011PriceN41S10A5L5BadGroup16
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup17
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup18
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup19
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup20
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup21
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup22
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup23

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroupSuper2Members : List (Nat × Nat) := erdos1011PriceN41S10A5L5BadGroup16Members ++ (erdos1011PriceN41S10A5L5BadGroup17Members ++ (erdos1011PriceN41S10A5L5BadGroup18Members ++ (erdos1011PriceN41S10A5L5BadGroup19Members ++ (erdos1011PriceN41S10A5L5BadGroup20Members ++ (erdos1011PriceN41S10A5L5BadGroup21Members ++ (erdos1011PriceN41S10A5L5BadGroup22Members ++ (erdos1011PriceN41S10A5L5BadGroup23Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroupSuper2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroupSuper2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroupSuper2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41S10A5L5BadGroup16Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup17Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup18Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup19Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup20Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup21Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup22Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup23Witness p h

#print axioms erdos1011PriceN41S10A5L5BadGroupSuper2Witness

end ProofLab.Erdos1011N41
