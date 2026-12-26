import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceS10A5L5Reps
import ProofLab.Erdos1011PriceS10A5L5BadGroup0
import ProofLab.Erdos1011PriceS10A5L5BadGroup1
import ProofLab.Erdos1011PriceS10A5L5BadGroup2
import ProofLab.Erdos1011PriceS10A5L5BadGroup3
import ProofLab.Erdos1011PriceS10A5L5BadGroup4
import ProofLab.Erdos1011PriceS10A5L5BadGroup5
import ProofLab.Erdos1011PriceS10A5L5BadGroup6
import ProofLab.Erdos1011PriceS10A5L5BadGroup7
import ProofLab.Erdos1011PriceS10A5L5BadGroup8
import ProofLab.Erdos1011PriceS10A5L5BadGroup9
import ProofLab.Erdos1011PriceS10A5L5BadGroup10
import ProofLab.Erdos1011PriceS10A5L5BadGroup11

def erdos1011PriceS10A5L5Limit (R : Nat) : Nat := 2 * (73 - 21) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A5L5Bad : List (Nat × Nat) := erdos1011PriceS10A5L5BadGroup0Members ++ (erdos1011PriceS10A5L5BadGroup1Members ++ (erdos1011PriceS10A5L5BadGroup2Members ++ (erdos1011PriceS10A5L5BadGroup3Members ++ (erdos1011PriceS10A5L5BadGroup4Members ++ (erdos1011PriceS10A5L5BadGroup5Members ++ (erdos1011PriceS10A5L5BadGroup6Members ++ (erdos1011PriceS10A5L5BadGroup7Members ++ (erdos1011PriceS10A5L5BadGroup8Members ++ (erdos1011PriceS10A5L5BadGroup9Members ++ (erdos1011PriceS10A5L5BadGroup10Members ++ (erdos1011PriceS10A5L5BadGroup11Members)))))))))))

theorem erdos1011PriceS10A5L5BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A5L5Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A5L5Bad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011PriceS10A5L5BadGroup0Witness p h
  · exact erdos1011PriceS10A5L5BadGroup1Witness p h
  · exact erdos1011PriceS10A5L5BadGroup2Witness p h
  · exact erdos1011PriceS10A5L5BadGroup3Witness p h
  · exact erdos1011PriceS10A5L5BadGroup4Witness p h
  · exact erdos1011PriceS10A5L5BadGroup5Witness p h
  · exact erdos1011PriceS10A5L5BadGroup6Witness p h
  · exact erdos1011PriceS10A5L5BadGroup7Witness p h
  · exact erdos1011PriceS10A5L5BadGroup8Witness p h
  · exact erdos1011PriceS10A5L5BadGroup9Witness p h
  · exact erdos1011PriceS10A5L5BadGroup10Witness p h
  · exact erdos1011PriceS10A5L5BadGroup11Witness p h

#print axioms erdos1011PriceS10A5L5BadWitness
