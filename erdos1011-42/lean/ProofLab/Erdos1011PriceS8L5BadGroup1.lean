import ProofLab.Erdos1011PriceS8L5Reps
import ProofLab.Erdos1011OrbitS8L5R111J37P0
import ProofLab.Erdos1011OrbitS8L5R111J37P1
import ProofLab.Erdos1011OrbitS8L5R111J37P2
import ProofLab.Erdos1011OrbitS8L5R125J37P0
import ProofLab.Erdos1011OrbitS8L5R125J37P1
import ProofLab.Erdos1011OrbitS8L5R237J37P0
import ProofLab.Erdos1011OrbitS8L5R237J37P1
import ProofLab.Erdos1011OrbitS8L5R111J97P0

def erdos1011PriceS8L5BadGroup1Members : List (Nat × Nat) := erdos1011OrbitS8L5R111J37P0Members ++ (erdos1011OrbitS8L5R111J37P1Members ++ (erdos1011OrbitS8L5R111J37P2Members ++ (erdos1011OrbitS8L5R125J37P0Members ++ (erdos1011OrbitS8L5R125J37P1Members ++ (erdos1011OrbitS8L5R237J37P0Members ++ (erdos1011OrbitS8L5R237J37P1Members ++ (erdos1011OrbitS8L5R111J97P0Members)))))))

theorem erdos1011PriceS8L5BadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L5BadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceS8L5BadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,37),by decide,erdos1011OrbitS8L5R111J37P0Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS8L5R111J37P1Witness p h⟩
  · exact ⟨(111,37),by decide,erdos1011OrbitS8L5R111J37P2Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS8L5R125J37P0Witness p h⟩
  · exact ⟨(125,37),by decide,erdos1011OrbitS8L5R125J37P1Witness p h⟩
  · exact ⟨(237,37),by decide,erdos1011OrbitS8L5R237J37P0Witness p h⟩
  · exact ⟨(237,37),by decide,erdos1011OrbitS8L5R237J37P1Witness p h⟩
  · exact ⟨(111,97),by decide,erdos1011OrbitS8L5R111J97P0Witness p h⟩

#print axioms erdos1011PriceS8L5BadGroup1Witness
