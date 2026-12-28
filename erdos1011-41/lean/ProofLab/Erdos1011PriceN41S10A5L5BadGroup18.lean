import ProofLab.Erdos1011PriceN41S10A5L5Reps
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P5
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P6
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P7
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P8
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P9
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P10
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P11
import ProofLab.Erdos1011OrbitN41S10A5L5R495J101P12

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L5BadGroup18Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L5R495J101P5Members ++ (erdos1011OrbitN41S10A5L5R495J101P6Members ++ (erdos1011OrbitN41S10A5L5R495J101P7Members ++ (erdos1011OrbitN41S10A5L5R495J101P8Members ++ (erdos1011OrbitN41S10A5L5R495J101P9Members ++ (erdos1011OrbitN41S10A5L5R495J101P10Members ++ (erdos1011OrbitN41S10A5L5R495J101P11Members ++ (erdos1011OrbitN41S10A5L5R495J101P12Members)))))))

theorem erdos1011PriceN41S10A5L5BadGroup18Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5BadGroup18Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L5BadGroup18Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P5Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P6Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P7Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P8Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P9Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P10Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P11Witness p h⟩
  · exact ⟨(495,101),by decide,erdos1011OrbitN41S10A5L5R495J101P12Witness p h⟩

#print axioms erdos1011PriceN41S10A5L5BadGroup18Witness

end ProofLab.Erdos1011N41
