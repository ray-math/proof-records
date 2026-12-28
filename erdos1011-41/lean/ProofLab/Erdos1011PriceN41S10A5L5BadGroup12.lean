import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P2
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P3
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P4
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P5
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P6
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P7
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P8
import ProofLab.Erdos1011OrbitN41S10A5L5R239J101P9

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroup12Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L5R239J101P2Members ++ (erdos1011OrbitN41S10A5L5R239J101P3Members ++ (erdos1011OrbitN41S10A5L5R239J101P4Members ++ (erdos1011OrbitN41S10A5L5R239J101P5Members ++ (erdos1011OrbitN41S10A5L5R239J101P6Members ++ (erdos1011OrbitN41S10A5L5R239J101P7Members ++ (erdos1011OrbitN41S10A5L5R239J101P8Members ++ (erdos1011OrbitN41S10A5L5R239J101P9Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroup12Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroup12Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroup12Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P2Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P3Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P4Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P5Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P6Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P7Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P8Witness p h⟩
  · exact ⟨(239,101),by decide,erdos1011OrbitN41S10A5L5R239J101P9Witness p h⟩

#print axioms erdos1011PriceN41S10A5L5BadGroup12Witness

end ProofLab.Erdos1011N41
