import ProofLab.Erdos1011PriceN41S10A6L7EdgeReps
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR471J405P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR471J405P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR501J405P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR447J405P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR447J405P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR503J405P0
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR503J405P1
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR511J405P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L7EdgeBadGroup3Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L7EdgeR471J405P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR471J405P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR501J405P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR447J405P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR447J405P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR503J405P0Members ++ (erdos1011OrbitN41S10A6L7EdgeR503J405P1Members ++ (erdos1011OrbitN41S10A6L7EdgeR511J405P0Members)))))))

theorem erdos1011PriceN41S10A6L7EdgeBadGroup3Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L7EdgeBadGroup3Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L7EdgeBadGroup3Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(471,405),by decide,erdos1011OrbitN41S10A6L7EdgeR471J405P0Witness p h⟩
  · exact ⟨(471,405),by decide,erdos1011OrbitN41S10A6L7EdgeR471J405P1Witness p h⟩
  · exact ⟨(501,405),by decide,erdos1011OrbitN41S10A6L7EdgeR501J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitN41S10A6L7EdgeR447J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitN41S10A6L7EdgeR447J405P1Witness p h⟩
  · exact ⟨(503,405),by decide,erdos1011OrbitN41S10A6L7EdgeR503J405P0Witness p h⟩
  · exact ⟨(503,405),by decide,erdos1011OrbitN41S10A6L7EdgeR503J405P1Witness p h⟩
  · exact ⟨(511,405),by decide,erdos1011OrbitN41S10A6L7EdgeR511J405P0Witness p h⟩

#print axioms erdos1011PriceN41S10A6L7EdgeBadGroup3Witness

end ProofLab.Erdos1011N41
