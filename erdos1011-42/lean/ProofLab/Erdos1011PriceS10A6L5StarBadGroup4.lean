import ProofLab.Erdos1011PriceS10A6L5StarReps
import ProofLab.Erdos1011OrbitS10A6L5StarR253J101P3
import ProofLab.Erdos1011OrbitS10A6L5StarR253J101P4
import ProofLab.Erdos1011OrbitS10A6L5StarR253J101P5
import ProofLab.Erdos1011OrbitS10A6L5StarR253J101P6
import ProofLab.Erdos1011OrbitS10A6L5StarR239J225P0
import ProofLab.Erdos1011OrbitS10A6L5StarR239J225P1
import ProofLab.Erdos1011OrbitS10A6L5StarR239J225P2
import ProofLab.Erdos1011OrbitS10A6L5StarR239J225P3

def erdos1011PriceS10A6L5StarBadGroup4Members : List (Nat × Nat) := erdos1011OrbitS10A6L5StarR253J101P3Members ++ (erdos1011OrbitS10A6L5StarR253J101P4Members ++ (erdos1011OrbitS10A6L5StarR253J101P5Members ++ (erdos1011OrbitS10A6L5StarR253J101P6Members ++ (erdos1011OrbitS10A6L5StarR239J225P0Members ++ (erdos1011OrbitS10A6L5StarR239J225P1Members ++ (erdos1011OrbitS10A6L5StarR239J225P2Members ++ (erdos1011OrbitS10A6L5StarR239J225P3Members)))))))

theorem erdos1011PriceS10A6L5StarBadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS10A6L5StarBadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceS10A6L5StarBadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A6L5StarR253J101P3Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A6L5StarR253J101P4Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A6L5StarR253J101P5Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitS10A6L5StarR253J101P6Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitS10A6L5StarR239J225P0Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitS10A6L5StarR239J225P1Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitS10A6L5StarR239J225P2Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitS10A6L5StarR239J225P3Witness p h⟩

#print axioms erdos1011PriceS10A6L5StarBadGroup4Witness
