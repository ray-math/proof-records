import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceS10A6L5StarReps
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup0
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup1
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup2
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup3
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup4
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup5
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup6
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup7
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup8
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup9
import ProofLab.Erdos1011PriceS10A6L5StarBadGroup10

def erdos1011PriceS10A6L5StarLimit (R : Nat) : Nat := 2 * (73 - 19) + (if R = 1023 then 1 else 3)
def erdos1011PriceS10A6L5StarBad : List (Nat × Nat) := erdos1011PriceS10A6L5StarBadGroup0Members ++ (erdos1011PriceS10A6L5StarBadGroup1Members ++ (erdos1011PriceS10A6L5StarBadGroup2Members ++ (erdos1011PriceS10A6L5StarBadGroup3Members ++ (erdos1011PriceS10A6L5StarBadGroup4Members ++ (erdos1011PriceS10A6L5StarBadGroup5Members ++ (erdos1011PriceS10A6L5StarBadGroup6Members ++ (erdos1011PriceS10A6L5StarBadGroup7Members ++ (erdos1011PriceS10A6L5StarBadGroup8Members ++ (erdos1011PriceS10A6L5StarBadGroup9Members ++ (erdos1011PriceS10A6L5StarBadGroup10Members))))))))))

theorem erdos1011PriceS10A6L5StarBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L5StarBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L5StarBad,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact erdos1011PriceS10A6L5StarBadGroup0Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup1Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup2Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup3Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup4Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup5Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup6Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup7Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup8Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup9Witness p h
  · exact erdos1011PriceS10A6L5StarBadGroup10Witness p h

#print axioms erdos1011PriceS10A6L5StarBadWitness
