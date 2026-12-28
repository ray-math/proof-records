import ProofLab.Erdos1011PriceN41S9A5L5Reps
import ProofLab.Erdos1011OrbitN41S9A5L5R253J229P0
import ProofLab.Erdos1011OrbitN41S9A5L5R255J229P0
import ProofLab.Erdos1011OrbitN41S9A5L5R509J229P0
import ProofLab.Erdos1011OrbitN41S9A5L5R511J229P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A5L5BadGroup6Members : List (Nat × Nat) := erdos1011OrbitN41S9A5L5R253J229P0Members ++ (erdos1011OrbitN41S9A5L5R255J229P0Members ++ (erdos1011OrbitN41S9A5L5R509J229P0Members ++ (erdos1011OrbitN41S9A5L5R511J229P0Members)))

theorem erdos1011PriceN41S9A5L5BadGroup6Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A5L5BadGroup6Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A5L5Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 5 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A5L5BadGroup6Members,List.mem_append] at h
  rcases h with h | h | h | h
  · exact ⟨(253,229),by decide,erdos1011OrbitN41S9A5L5R253J229P0Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitN41S9A5L5R255J229P0Witness p h⟩
  · exact ⟨(509,229),by decide,erdos1011OrbitN41S9A5L5R509J229P0Witness p h⟩
  · exact ⟨(511,229),by decide,erdos1011OrbitN41S9A5L5R511J229P0Witness p h⟩

#print axioms erdos1011PriceN41S9A5L5BadGroup6Witness

end ProofLab.Erdos1011N41
