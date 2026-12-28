import ProofLab.Erdos1011PriceN41FreshS8L5Reps
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R47J37P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R103J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R103J37P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R61J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R109J37P0
import ProofLab.Erdos1011OrbitN41FreshS8L5R109J37P1
import ProofLab.Erdos1011OrbitN41FreshS8L5R109J37P2

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L5BadGroup1Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L5R47J37P0Members ++ (erdos1011OrbitN41FreshS8L5R47J37P1Members ++ (erdos1011OrbitN41FreshS8L5R103J37P0Members ++ (erdos1011OrbitN41FreshS8L5R103J37P1Members ++ (erdos1011OrbitN41FreshS8L5R61J37P0Members ++ (erdos1011OrbitN41FreshS8L5R109J37P0Members ++ (erdos1011OrbitN41FreshS8L5R109J37P1Members ++ (erdos1011OrbitN41FreshS8L5R109J37P2Members)))))))

theorem erdos1011PriceN41FreshS8L5BadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L5BadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L5BadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(47,37),by decide,erdos1011OrbitN41FreshS8L5R47J37P0Witness p h⟩
  · exact ⟨(47,37),by decide,erdos1011OrbitN41FreshS8L5R47J37P1Witness p h⟩
  · exact ⟨(103,37),by decide,erdos1011OrbitN41FreshS8L5R103J37P0Witness p h⟩
  · exact ⟨(103,37),by decide,erdos1011OrbitN41FreshS8L5R103J37P1Witness p h⟩
  · exact ⟨(61,37),by decide,erdos1011OrbitN41FreshS8L5R61J37P0Witness p h⟩
  · exact ⟨(109,37),by decide,erdos1011OrbitN41FreshS8L5R109J37P0Witness p h⟩
  · exact ⟨(109,37),by decide,erdos1011OrbitN41FreshS8L5R109J37P1Witness p h⟩
  · exact ⟨(109,37),by decide,erdos1011OrbitN41FreshS8L5R109J37P2Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L5BadGroup1Witness

end ProofLab.Erdos1011N41
