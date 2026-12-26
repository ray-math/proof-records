import ProofLab.Erdos1011PriceS8L5Reps
import ProofLab.Erdos1011OrbitS8L5R111J97P1
import ProofLab.Erdos1011OrbitS8L5R119J97P0
import ProofLab.Erdos1011OrbitS8L5R119J97P1
import ProofLab.Erdos1011OrbitS8L5R127J37P0
import ProofLab.Erdos1011OrbitS8L5R127J37P1
import ProofLab.Erdos1011OrbitS8L5R127J97P0
import ProofLab.Erdos1011OrbitS8L5R103J101P0
import ProofLab.Erdos1011OrbitS8L5R111J101P0

def erdos1011PriceS8L5BadGroup2Members : List (Nat × Nat) := erdos1011OrbitS8L5R111J97P1Members ++ (erdos1011OrbitS8L5R119J97P0Members ++ (erdos1011OrbitS8L5R119J97P1Members ++ (erdos1011OrbitS8L5R127J37P0Members ++ (erdos1011OrbitS8L5R127J37P1Members ++ (erdos1011OrbitS8L5R127J97P0Members ++ (erdos1011OrbitS8L5R103J101P0Members ++ (erdos1011OrbitS8L5R111J101P0Members)))))))

theorem erdos1011PriceS8L5BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L5BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceS8L5BadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(111,97),by decide,erdos1011OrbitS8L5R111J97P1Witness p h⟩
  · exact ⟨(119,97),by decide,erdos1011OrbitS8L5R119J97P0Witness p h⟩
  · exact ⟨(119,97),by decide,erdos1011OrbitS8L5R119J97P1Witness p h⟩
  · exact ⟨(127,37),by decide,erdos1011OrbitS8L5R127J37P0Witness p h⟩
  · exact ⟨(127,37),by decide,erdos1011OrbitS8L5R127J37P1Witness p h⟩
  · exact ⟨(127,97),by decide,erdos1011OrbitS8L5R127J97P0Witness p h⟩
  · exact ⟨(103,101),by decide,erdos1011OrbitS8L5R103J101P0Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitS8L5R111J101P0Witness p h⟩

#print axioms erdos1011PriceS8L5BadGroup2Witness
