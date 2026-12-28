import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011OrbitN41FreshS8L5R239J101P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R253J101P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R239J225P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R247J225P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R255J101P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R255J225P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R231J229P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R237J229P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5BadGroup6Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L5R239J101P1Members ++ (erdos1011OrbitN41FreshS8L5R253J101P0Members ++ (erdos1011OrbitN41FreshS8L5R239J225P0Members ++ (erdos1011OrbitN41FreshS8L5R247J225P0Members ++ (erdos1011OrbitN41FreshS8L5R255J101P0Members ++ (erdos1011OrbitN41FreshS8L5R255J225P0Members ++ (erdos1011OrbitN41FreshS8L5R231J229P0Members ++ (erdos1011OrbitN41FreshS8L5R237J229P0Members)))))))

theorem erdos1011PriceN41FreshS8L5BadGroup6Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5BadGroup6Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5BadGroup6Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(239,101),by decide,erdos1011OrbitN41FreshS8L5R239J101P1Witness p h⟩
  · exact ⟨(253,101),by decide,erdos1011OrbitN41FreshS8L5R253J101P0Witness p h⟩
  · exact ⟨(239,225),by decide,erdos1011OrbitN41FreshS8L5R239J225P0Witness p h⟩
  · exact ⟨(247,225),by decide,erdos1011OrbitN41FreshS8L5R247J225P0Witness p h⟩
  · exact ⟨(255,101),by decide,erdos1011OrbitN41FreshS8L5R255J101P0Witness p h⟩
  · exact ⟨(255,225),by decide,erdos1011OrbitN41FreshS8L5R255J225P0Witness p h⟩
  · exact ⟨(231,229),by decide,erdos1011OrbitN41FreshS8L5R231J229P0Witness p h⟩
  · exact ⟨(237,229),by decide,erdos1011OrbitN41FreshS8L5R237J229P0Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L5BadGroup6Witness

end ProofLab.Erdos1011N41
