import ProofLab.Erdos1011PriceN41S10A5L5BadGroup8
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup9
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup10
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup11
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup12
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup13
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup14
import ProofLab.Erdos1011PriceN41S10A5L5BadGroup15

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroupSuper1Members : List (Nat × Nat) := erdos1011PriceN41S10A5L5BadGroup8Members ++ (erdos1011PriceN41S10A5L5BadGroup9Members ++ (erdos1011PriceN41S10A5L5BadGroup10Members ++ (erdos1011PriceN41S10A5L5BadGroup11Members ++ (erdos1011PriceN41S10A5L5BadGroup12Members ++ (erdos1011PriceN41S10A5L5BadGroup13Members ++ (erdos1011PriceN41S10A5L5BadGroup14Members ++ (erdos1011PriceN41S10A5L5BadGroup15Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroupSuper1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroupSuper1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroupSuper1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact erdos1011PriceN41S10A5L5BadGroup8Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup9Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup10Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup11Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup12Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup13Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup14Witness p h
  · exact erdos1011PriceN41S10A5L5BadGroup15Witness p h

#print axioms erdos1011PriceN41S10A5L5BadGroupSuper1Witness

end ProofLab.Erdos1011N41
