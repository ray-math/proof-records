import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011OrbitN41FreshS8L5R239J229P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R253J229P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R255J229P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5BadGroup7Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L5R239J229P0Members ++ (erdos1011OrbitN41FreshS8L5R253J229P0Members ++ (erdos1011OrbitN41FreshS8L5R255J229P0Members))

theorem erdos1011PriceN41FreshS8L5BadGroup7Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5BadGroup7Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5BadGroup7Members,List.mem_append] at h
  rcases h with h | h | h
  · exact ⟨(239,229),by decide,erdos1011OrbitN41FreshS8L5R239J229P0Witness p h⟩
  · exact ⟨(253,229),by decide,erdos1011OrbitN41FreshS8L5R253J229P0Witness p h⟩
  · exact ⟨(255,229),by decide,erdos1011OrbitN41FreshS8L5R255J229P0Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L5BadGroup7Witness

end ProofLab.Erdos1011N41
