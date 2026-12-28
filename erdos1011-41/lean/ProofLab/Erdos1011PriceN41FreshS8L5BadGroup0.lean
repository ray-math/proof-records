import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011OrbitN41FreshS8L5R31J5P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J5P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J5P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R61J5P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J33P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J33P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R55J33P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R55J33P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5BadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L5R31J5P0Members ++ (erdos1011OrbitN41FreshS8L5R47J5P0Members ++ (erdos1011OrbitN41FreshS8L5R47J5P1Members ++ (erdos1011OrbitN41FreshS8L5R61J5P0Members ++ (erdos1011OrbitN41FreshS8L5R47J33P0Members ++ (erdos1011OrbitN41FreshS8L5R47J33P1Members ++ (erdos1011OrbitN41FreshS8L5R55J33P0Members ++ (erdos1011OrbitN41FreshS8L5R55J33P1Members)))))))

theorem erdos1011PriceN41FreshS8L5BadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5BadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5BadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(31,5),by decide,erdos1011OrbitN41FreshS8L5R31J5P0Witness p h⟩
  · exact ⟨(47,5),by decide,erdos1011OrbitN41FreshS8L5R47J5P0Witness p h⟩
  · exact ⟨(47,5),by decide,erdos1011OrbitN41FreshS8L5R47J5P1Witness p h⟩
  · exact ⟨(61,5),by decide,erdos1011OrbitN41FreshS8L5R61J5P0Witness p h⟩
  · exact ⟨(47,33),by decide,erdos1011OrbitN41FreshS8L5R47J33P0Witness p h⟩
  · exact ⟨(47,33),by decide,erdos1011OrbitN41FreshS8L5R47J33P1Witness p h⟩
  · exact ⟨(55,33),by decide,erdos1011OrbitN41FreshS8L5R55J33P0Witness p h⟩
  · exact ⟨(55,33),by decide,erdos1011OrbitN41FreshS8L5R55J33P1Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L5BadGroup0Witness

end ProofLab.Erdos1011N41
