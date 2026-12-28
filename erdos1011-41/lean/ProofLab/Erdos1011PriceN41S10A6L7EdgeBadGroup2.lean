import ProofLab.Erdos1011PriceN41S10A6L7EdgeReps
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR471J149P2
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR471J149P3
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR501J149P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR501J149P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR445J389P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR445J389P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR431J393P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR255J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L7EdgeBadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L7EdgeR471J149P2Members ++ (erdos1011OrbitN41S10A6L7EdgeR471J149P3Members ++ (erdos1011OrbitN41S10A6L7EdgeR501J149P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR501J149P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR445J389P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR445J389P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR431J393P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR255J149P0Members)))))))

theorem erdos1011PriceN41S10A6L7EdgeBadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L7EdgeBadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L7EdgeBadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A6L7EdgeR471J149P2Witness p h⟩
  · exact ⟨(471,149),by decide,erdos1011OrbitN41S10A6L7EdgeR471J149P3Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitN41S10A6L7EdgeR501J149P0Witness p h⟩
  · exact ⟨(501,149),by decide,erdos1011OrbitN41S10A6L7EdgeR501J149P1Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitN41S10A6L7EdgeR445J389P0Witness p h⟩
  · exact ⟨(445,389),by decide,erdos1011OrbitN41S10A6L7EdgeR445J389P1Witness p h⟩
  · exact ⟨(431,393),by decide,erdos1011OrbitN41S10A6L7EdgeR431J393P0Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitN41S10A6L7EdgeR255J149P0Witness p h⟩

#print axioms erdos1011PriceN41S10A6L7EdgeBadGroup2Witness

end ProofLab.Erdos1011N41
