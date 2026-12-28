import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J101P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR111J101P4
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J101P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J101P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR125J101P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR237J101P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR237J101P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR237J101P2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup4Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR111J101P3Members ++ (erdos1011OrbitN41S10A6L5StarR111J101P4Members ++ (erdos1011OrbitN41S10A6L5StarR125J101P0Members ++ (erdos1011OrbitN41S10A6L5StarR125J101P1Members ++ (erdos1011OrbitN41S10A6L5StarR125J101P2Members ++ (erdos1011OrbitN41S10A6L5StarR237J101P0Members ++ (erdos1011OrbitN41S10A6L5StarR237J101P1Members ++ (erdos1011OrbitN41S10A6L5StarR237J101P2Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,101),by decide,erdos1011OrbitN41S10A6L5StarR111J101P3Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41S10A6L5StarR111J101P4Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitN41S10A6L5StarR125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitN41S10A6L5StarR125J101P1Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitN41S10A6L5StarR125J101P2Witness p h⟩
  · exact ⟨(237,101),by decide,erdos1011OrbitN41S10A6L5StarR237J101P0Witness p h⟩
  · exact ⟨(237,101),by decide,erdos1011OrbitN41S10A6L5StarR237J101P1Witness p h⟩
  · exact ⟨(237,101),by decide,erdos1011OrbitN41S10A6L5StarR237J101P2Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup4Witness

end ProofLab.Erdos1011N41
