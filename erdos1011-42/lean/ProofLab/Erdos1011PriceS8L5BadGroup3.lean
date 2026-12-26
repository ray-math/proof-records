import ProofLab.Erdos1011PriceS8L5Reps
import ProofLab.Erdos1011OrbitS8L5R111J101P1
import ProofLab.Erdos1011OrbitS8L5R231J101P0
import ProofLab.Erdos1011OrbitS8L5R125J101P0
import ProofLab.Erdos1011OrbitS8L5R237J101P0
import ProofLab.Erdos1011OrbitS8L5R237J101P1
import ProofLab.Erdos1011OrbitS8L5R127J101P0
import ProofLab.Erdos1011OrbitS8L5R239J101P0
import ProofLab.Erdos1011OrbitS8L5R239J101P1

def erdos1011PriceS8L5BadGroup3Members : List (Nat × Nat) := erdos1011OrbitS8L5R111J101P1Members ++ (erdos1011OrbitS8L5R231J101P0Members ++ (erdos1011OrbitS8L5R125J101P0Members ++ (erdos1011OrbitS8L5R237J101P0Members ++ (erdos1011OrbitS8L5R237J101P1Members ++ (erdos1011OrbitS8L5R127J101P0Members ++ (erdos1011OrbitS8L5R239J101P0Members ++ (erdos1011OrbitS8L5R239J101P1Members)))))))

theorem erdos1011PriceS8L5BadGroup3Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L5BadGroup3Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceS8L5BadGroup3Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,101),by decide,erdos1011OrbitS8L5R111J101P1Witness p h⟩
  · exact ⟨(231,101),by decide,erdos1011OrbitS8L5R231J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS8L5R125J101P0Witness p h⟩
  · exact ⟨(237,101),by decide,erdos1011OrbitS8L5R237J101P0Witness p h⟩
  · exact ⟨(237,101),by decide,erdos1011OrbitS8L5R237J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS8L5R127J101P0Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitS8L5R239J101P0Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitS8L5R239J101P1Witness p h⟩

#print axioms erdos1011PriceS8L5BadGroup3Witness
