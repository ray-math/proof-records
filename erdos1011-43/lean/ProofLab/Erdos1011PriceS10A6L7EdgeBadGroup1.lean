import ProofLab.Erdos1011PriceS10A6L7EdgeReps
import ProofLab.Erdos1011OrbitS10A6L7EdgeR501J405P0
import ProofLab.Erdos1011OrbitS10A6L7EdgeR447J405P0
import ProofLab.Erdos1011OrbitS10A6L7EdgeR447J405P1
import ProofLab.Erdos1011OrbitS10A6L7EdgeR503J405P0
import ProofLab.Erdos1011OrbitS10A6L7EdgeR503J405P1
import ProofLab.Erdos1011OrbitS10A6L7EdgeR511J405P0

def erdos1011PriceS10A6L7EdgeBadGroup1Members : List (Nat × Nat) := erdos1011OrbitS10A6L7EdgeR501J405P0Members ++ (erdos1011OrbitS10A6L7EdgeR447J405P0Members ++ (erdos1011OrbitS10A6L7EdgeR447J405P1Members ++ (erdos1011OrbitS10A6L7EdgeR503J405P0Members ++ (erdos1011OrbitS10A6L7EdgeR503J405P1Members ++ (erdos1011OrbitS10A6L7EdgeR511J405P0Members)))))

theorem erdos1011PriceS10A6L7EdgeBadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L7EdgeBadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L7EdgeBadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨(501,405),by decide,erdos1011OrbitS10A6L7EdgeR501J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitS10A6L7EdgeR447J405P0Witness p h⟩
  · exact ⟨(447,405),by decide,erdos1011OrbitS10A6L7EdgeR447J405P1Witness p h⟩
  · exact ⟨(503,405),by decide,erdos1011OrbitS10A6L7EdgeR503J405P0Witness p h⟩
  · exact ⟨(503,405),by decide,erdos1011OrbitS10A6L7EdgeR503J405P1Witness p h⟩
  · exact ⟨(511,405),by decide,erdos1011OrbitS10A6L7EdgeR511J405P0Witness p h⟩

#print axioms erdos1011PriceS10A6L7EdgeBadGroup1Witness
