import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J225P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J225P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J225P4
import ProofLab.Erdos1011OrbitN41S10A6L5StarR247J225P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR247J225P1
import ProofLab.Erdos1011OrbitN41S10A6L5StarR247J225P2
import ProofLab.Erdos1011OrbitN41S10A6L5StarR247J225P3
import ProofLab.Erdos1011OrbitN41S10A6L5StarR247J225P4

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup11Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR239J225P2Members ++ (erdos1011OrbitN41S10A6L5StarR239J225P3Members ++ (erdos1011OrbitN41S10A6L5StarR239J225P4Members ++ (erdos1011OrbitN41S10A6L5StarR247J225P0Members ++ (erdos1011OrbitN41S10A6L5StarR247J225P1Members ++ (erdos1011OrbitN41S10A6L5StarR247J225P2Members ++ (erdos1011OrbitN41S10A6L5StarR247J225P3Members ++ (erdos1011OrbitN41S10A6L5StarR247J225P4Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup11Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup11Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup11Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,225),by decide,erdos1011OrbitN41S10A6L5StarR239J225P2Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitN41S10A6L5StarR239J225P3Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitN41S10A6L5StarR239J225P4Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41S10A6L5StarR247J225P0Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41S10A6L5StarR247J225P1Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41S10A6L5StarR247J225P2Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41S10A6L5StarR247J225P3Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41S10A6L5StarR247J225P4Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup11Witness

end ProofLab.Erdos1011N41
