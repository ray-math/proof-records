import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011OrbitN41FreshS8L5R127J37P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R239J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R239J37P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R253J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R127J97P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R103J101P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R111J101P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R111J101P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5BadGroup4Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L5R127J37P1Members ++ (erdos1011OrbitN41FreshS8L5R239J37P0Members ++ (erdos1011OrbitN41FreshS8L5R239J37P1Members ++ (erdos1011OrbitN41FreshS8L5R253J37P0Members ++ (erdos1011OrbitN41FreshS8L5R127J97P0Members ++ (erdos1011OrbitN41FreshS8L5R103J101P0Members ++ (erdos1011OrbitN41FreshS8L5R111J101P0Members ++ (erdos1011OrbitN41FreshS8L5R111J101P1Members)))))))

theorem erdos1011PriceN41FreshS8L5BadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5BadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5BadGroup4Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(127,37),by decide,erdos1011OrbitN41FreshS8L5R127J37P1Witness p h⟩
  · exact ⟨(239,37),by decide,erdos1011OrbitN41FreshS8L5R239J37P0Witness p h⟩
  · exact ⟨(239,37),by decide,erdos1011OrbitN41FreshS8L5R239J37P1Witness p h⟩
  · exact ⟨(253,37),by decide,erdos1011OrbitN41FreshS8L5R253J37P0Witness p h⟩
  · exact ⟨(127,97),by decide,erdos1011OrbitN41FreshS8L5R127J97P0Witness p h⟩
  · exact ⟨(103,101),by decide,erdos1011OrbitN41FreshS8L5R103J101P0Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41FreshS8L5R111J101P0Witness p h⟩
  · exact ⟨(111,101),by decide,erdos1011OrbitN41FreshS8L5R111J101P1Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L5BadGroup4Witness

end ProofLab.Erdos1011N41
