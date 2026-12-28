import ProofLab.Erdos1011PriceN41S9A5L5Reps
import ProofLab.Erdos1011OrbitN41S9A5L5R253J101P0
import ProofLab.Erdos1011OrbitN41S9A5L5R253J101P1
import ProofLab.Erdos1011OrbitN41S9A5L5R253J101P2
import ProofLab.Erdos1011OrbitN41S9A5L5R255J101P0
import ProofLab.Erdos1011OrbitN41S9A5L5R255J101P1
import ProofLab.Erdos1011OrbitN41S9A5L5R255J101P2
import ProofLab.Erdos1011OrbitN41S9A5L5R239J229P0
import ProofLab.Erdos1011OrbitN41S9A5L5R239J229P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A5L5BadGroup5Members : List (Nat × Nat) := erdos1011OrbitN41S9A5L5R253J101P0Members ++ (erdos1011OrbitN41S9A5L5R253J101P1Members ++ (erdos1011OrbitN41S9A5L5R253J101P2Members ++ (erdos1011OrbitN41S9A5L5R255J101P0Members ++ (erdos1011OrbitN41S9A5L5R255J101P1Members ++ (erdos1011OrbitN41S9A5L5R255J101P2Members ++ (erdos1011OrbitN41S9A5L5R239J229P0Members ++ (erdos1011OrbitN41S9A5L5R239J229P1Members)))))))

theorem erdos1011PriceN41S9A5L5BadGroup5Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A5L5BadGroup5Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A5L5BadGroup5Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S9A5L5R253J101P0Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S9A5L5R253J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41S9A5L5R253J101P2Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitN41S9A5L5R255J101P0Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitN41S9A5L5R255J101P1Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitN41S9A5L5R255J101P2Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S9A5L5R239J229P0Witness p h⟩
  · exact ⟨(239,229),by decide,erdos1011OrbitN41S9A5L5R239J229P1Witness p h⟩

#print axioms erdos1011PriceN41S9A5L5BadGroup5Witness

end ProofLab.Erdos1011N41
