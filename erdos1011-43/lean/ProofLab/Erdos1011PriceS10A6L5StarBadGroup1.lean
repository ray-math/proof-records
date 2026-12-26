import ProofLab.Erdos1011PriceS10A6L5StarReps
import ProofLab.Erdos1011OrbitS10A6L5StarR127J97P1
import ProofLab.Erdos1011OrbitS10A6L5StarR127J97P2
import ProofLab.Erdos1011OrbitS10A6L5StarR125J101P0
import ProofLab.Erdos1011OrbitS10A6L5StarR125J101P1
import ProofLab.Erdos1011OrbitS10A6L5StarR125J101P2
import ProofLab.Erdos1011OrbitS10A6L5StarR127J101P0
import ProofLab.Erdos1011OrbitS10A6L5StarR127J101P1
import ProofLab.Erdos1011OrbitS10A6L5StarR127J101P2

def erdos1011PriceS10A6L5StarBadGroup1Members : List (Nat × Nat) := erdos1011OrbitS10A6L5StarR127J97P1Members ++ (erdos1011OrbitS10A6L5StarR127J97P2Members ++ (erdos1011OrbitS10A6L5StarR125J101P0Members ++ (erdos1011OrbitS10A6L5StarR125J101P1Members ++ (erdos1011OrbitS10A6L5StarR125J101P2Members ++ (erdos1011OrbitS10A6L5StarR127J101P0Members ++ (erdos1011OrbitS10A6L5StarR127J101P1Members ++ (erdos1011OrbitS10A6L5StarR127J101P2Members)))))))

theorem erdos1011PriceS10A6L5StarBadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L5StarBadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L5StarBadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(127,97),by decide,erdos1011OrbitS10A6L5StarR127J97P1Witness p h⟩
  · exact ⟨(127,97),by decide,erdos1011OrbitS10A6L5StarR127J97P2Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS10A6L5StarR125J101P0Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS10A6L5StarR125J101P1Witness p h⟩
  · exact ⟨(125,101),by decide,erdos1011OrbitS10A6L5StarR125J101P2Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A6L5StarR127J101P0Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A6L5StarR127J101P1Witness p h⟩
  · exact ⟨(127,101),by decide,erdos1011OrbitS10A6L5StarR127J101P2Witness p h⟩

#print axioms erdos1011PriceS10A6L5StarBadGroup1Witness
