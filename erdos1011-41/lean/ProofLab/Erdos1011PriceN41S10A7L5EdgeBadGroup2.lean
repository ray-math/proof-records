import ProofLab.Erdos1011PriceN41S10A7L5EdgeReps
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR239J101P8
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR239J101P9
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR239J101P10
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR239J101P11
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR239J101P12
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR253J101P0
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR253J101P1
import ProofLab.Erdos1011OrbitN41S10A7L5EdgeR253J101P2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A7L5EdgeBadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S10A7L5EdgeR239J101P8Members ++ (erdos1011OrbitN41S10A7L5EdgeR239J101P9Members ++ (erdos1011OrbitN41S10A7L5EdgeR239J101P10Members ++ (erdos1011OrbitN41S10A7L5EdgeR239J101P11Members ++ (erdos1011OrbitN41S10A7L5EdgeR239J101P12Members ++ (erdos1011OrbitN41S10A7L5EdgeR253J101P0Members ++ (erdos1011OrbitN41S10A7L5EdgeR253J101P1Members ++ (erdos1011OrbitN41S10A7L5EdgeR253J101P2Members)))))))

theorem erdos1011PriceN41S10A7L5EdgeBadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A7L5EdgeBadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A7L5EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A7L5EdgeBadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A7L5EdgeR239J101P8Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A7L5EdgeR239J101P9Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A7L5EdgeR239J101P10Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A7L5EdgeR239J101P11Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A7L5EdgeR239J101P12Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S10A7L5EdgeR253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S10A7L5EdgeR253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S10A7L5EdgeR253J101P2Witness p h⟩

#print axioms erdos1011PriceN41S10A7L5EdgeBadGroup2Witness

end ProofLab.Erdos1011N41
