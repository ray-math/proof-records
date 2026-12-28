import ProofLab.Erdos1011PriceN41S10A5L7Reps
import ProofLab.Erdos1011OrbitN41S10A5L7R191J133P1
import ProofLab.Erdos1011OrbitN41S10A5L7R223J133P0
import ProofLab.Erdos1011OrbitN41S10A5L7R223J133P1
import ProofLab.Erdos1011OrbitN41S10A5L7R253J133P0
import ProofLab.Erdos1011OrbitN41S10A5L7R191J137P0
import ProofLab.Erdos1011OrbitN41S10A5L7R191J137P1
import ProofLab.Erdos1011OrbitN41S10A5L7R251J137P0
import ProofLab.Erdos1011OrbitN41S10A5L7R251J137P1

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L7BadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L7R191J133P1Members ++ (erdos1011OrbitN41S10A5L7R223J133P0Members ++ (erdos1011OrbitN41S10A5L7R223J133P1Members ++ (erdos1011OrbitN41S10A5L7R253J133P0Members ++ (erdos1011OrbitN41S10A5L7R191J137P0Members ++ (erdos1011OrbitN41S10A5L7R191J137P1Members ++ (erdos1011OrbitN41S10A5L7R251J137P0Members ++ (erdos1011OrbitN41S10A5L7R251J137P1Members)))))))

theorem erdos1011PriceN41S10A5L7BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L7BadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(191,133),by decide,erdos1011OrbitN41S10A5L7R191J133P1Witness p h⟩
  · exact ⟨(223,133),by decide,erdos1011OrbitN41S10A5L7R223J133P0Witness p h⟩
  · exact ⟨(223,133),by decide,erdos1011OrbitN41S10A5L7R223J133P1Witness p h⟩
  · exact ⟨(253,133),by decide,erdos1011OrbitN41S10A5L7R253J133P0Witness p h⟩
  · exact ⟨(191,137),by decide,erdos1011OrbitN41S10A5L7R191J137P0Witness p h⟩
  · exact ⟨(191,137),by decide,erdos1011OrbitN41S10A5L7R191J137P1Witness p h⟩
  · exact ⟨(251,137),by decide,erdos1011OrbitN41S10A5L7R251J137P0Witness p h⟩
  · exact ⟨(251,137),by decide,erdos1011OrbitN41S10A5L7R251J137P1Witness p h⟩

#print axioms erdos1011PriceN41S10A5L7BadGroup2Witness

end ProofLab.Erdos1011N41
