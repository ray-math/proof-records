import ProofLab.Erdos1011PriceN41S9A6L5EdgeReps
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR63J37P0
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR111J101P0
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR111J101P1
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR111J101P2
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR125J101P0
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR125J101P1
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR127J101P0
import ProofLab.Erdos1011OrbitN41S9A6L5EdgeR127J101P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A6L5EdgeBadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41S9A6L5EdgeR63J37P0Members ++ (erdos1011OrbitN41S9A6L5EdgeR111J101P0Members ++ (erdos1011OrbitN41S9A6L5EdgeR111J101P1Members ++ (erdos1011OrbitN41S9A6L5EdgeR111J101P2Members ++ (erdos1011OrbitN41S9A6L5EdgeR125J101P0Members ++ (erdos1011OrbitN41S9A6L5EdgeR125J101P1Members ++ (erdos1011OrbitN41S9A6L5EdgeR127J101P0Members ++ (erdos1011OrbitN41S9A6L5EdgeR127J101P1Members)))))))

theorem erdos1011PriceN41S9A6L5EdgeBadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A6L5EdgeBadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A6L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A6L5EdgeBadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(63,37),by decide,erdos1011OrbitN41S9A6L5EdgeR63J37P0Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41S9A6L5EdgeR111J101P0Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41S9A6L5EdgeR111J101P1Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41S9A6L5EdgeR111J101P2Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitN41S9A6L5EdgeR125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitN41S9A6L5EdgeR125J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitN41S9A6L5EdgeR127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitN41S9A6L5EdgeR127J101P1Witness p h⟩

#print axioms erdos1011PriceN41S9A6L5EdgeBadGroup0Witness

end ProofLab.Erdos1011N41
