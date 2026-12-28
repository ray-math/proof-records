import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR255J225P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR255J225P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J229P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J229P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J229P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J229P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J229P4
import ProofLab.Erdos1011OrbitN41S10A6L5StarR253J229P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup13Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR255J225P1Members ++ (erdos1011OrbitN41S10A6L5StarR255J225P2Members ++ (erdos1011OrbitN41S10A6L5StarR239J229P0Members ++ (erdos1011OrbitN41S10A6L5StarR239J229P1Members ++ (erdos1011OrbitN41S10A6L5StarR239J229P2Members ++ (erdos1011OrbitN41S10A6L5StarR239J229P3Members ++ (erdos1011OrbitN41S10A6L5StarR239J229P4Members ++ (erdos1011OrbitN41S10A6L5StarR253J229P0Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup13Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup13Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup13Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(255,225),by decide,erdos1011OrbitN41S10A6L5StarR255J225P1Witness p h⟩
  · exact ⟨(255,225),by decide,erdos1011OrbitN41S10A6L5StarR255J225P2Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S10A6L5StarR239J229P0Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S10A6L5StarR239J229P1Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S10A6L5StarR239J229P2Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S10A6L5StarR239J229P3Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S10A6L5StarR239J229P4Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitN41S10A6L5StarR253J229P0Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup13Witness

end ProofLab.Erdos1011N41
