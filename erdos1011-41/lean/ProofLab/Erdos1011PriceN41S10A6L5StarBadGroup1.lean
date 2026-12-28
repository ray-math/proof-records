import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J37P6
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J37P7
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J37P8
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J37P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J37P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J37P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J37P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J37P4

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup1Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR111J37P6Members ++ (erdos1011OrbitN41S10A6L5StarR111J37P7Members ++ (erdos1011OrbitN41S10A6L5StarR111J37P8Members ++ (erdos1011OrbitN41S10A6L5StarR125J37P0Members ++ (erdos1011OrbitN41S10A6L5StarR125J37P1Members ++ (erdos1011OrbitN41S10A6L5StarR125J37P2Members ++ (erdos1011OrbitN41S10A6L5StarR125J37P3Members ++ (erdos1011OrbitN41S10A6L5StarR125J37P4Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,37),by decide,erdos1011OrbitN41S10A6L5StarR111J37P6Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitN41S10A6L5StarR111J37P7Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitN41S10A6L5StarR111J37P8Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitN41S10A6L5StarR125J37P0Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitN41S10A6L5StarR125J37P1Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitN41S10A6L5StarR125J37P2Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitN41S10A6L5StarR125J37P3Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitN41S10A6L5StarR125J37P4Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup1Witness

end ProofLab.Erdos1011N41
