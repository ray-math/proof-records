import ProofLab.Erdos1011PriceN41S10A6L5StarReps
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P7
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P8
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P9
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P10
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P11
import ProofLab.Erdos1011OrbitN41S10A6L5StarR493J101P12
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J225P0
import ProofLab.Erdos1011OrbitN41S10A6L5StarR239J225P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L5StarBadGroup10Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L5StarR493J101P7Members ++ (erdos1011OrbitN41S10A6L5StarR493J101P8Members ++ (erdos1011OrbitN41S10A6L5StarR493J101P9Members ++ (erdos1011OrbitN41S10A6L5StarR493J101P10Members ++ (erdos1011OrbitN41S10A6L5StarR493J101P11Members ++ (erdos1011OrbitN41S10A6L5StarR493J101P12Members ++ (erdos1011OrbitN41S10A6L5StarR239J225P0Members ++ (erdos1011OrbitN41S10A6L5StarR239J225P1Members)))))))

theorem erdos1011PriceN41S10A6L5StarBadGroup10Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarBadGroup10Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L5StarReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A6L5StarBadGroup10Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P7Witness p h⟩
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P8Witness p h⟩
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P9Witness p h⟩
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P10Witness p h⟩
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P11Witness p h⟩
  · exact ⟨(493,101),by decide,erdos1011OrbitN41S10A6L5StarR493J101P12Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitN41S10A6L5StarR239J225P0Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitN41S10A6L5StarR239J225P1Witness p h⟩

#print axioms erdos1011PriceN41S10A6L5StarBadGroup10Witness

end ProofLab.Erdos1011N41
