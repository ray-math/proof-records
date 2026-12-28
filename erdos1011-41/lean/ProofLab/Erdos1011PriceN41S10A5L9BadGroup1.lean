import ProofLab.Erdos1011PriceN41S10A5L9Reps
import ProofLab.Erdos1011OrbitN41S10A5L9R479J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R503J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R863J597P0
import ProofLab.Erdos1011OrbitN41S10A5L9R983J597P0
import ProofLab.Erdos1011OrbitN41S10A5L9R989J597P0
import ProofLab.Erdos1011OrbitN41S10A5L9R991J597P0
import ProofLab.Erdos1011OrbitN41S10A5L9R1015J597P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L9BadGroup1Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L9R479J85P0Members ++ (erdos1011OrbitN41S10A5L9R503J85P0Members ++ (erdos1011OrbitN41S10A5L9R863J597P0Members ++ (erdos1011OrbitN41S10A5L9R983J597P0Members ++ (erdos1011OrbitN41S10A5L9R989J597P0Members ++ (erdos1011OrbitN41S10A5L9R991J597P0Members ++ (erdos1011OrbitN41S10A5L9R1015J597P0Members))))))

theorem erdos1011PriceN41S10A5L9BadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L9BadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L9Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L9BadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h
  · exact ⟨(479,85),by decide,erdos1011OrbitN41S10A5L9R479J85P0Witness p h⟩
  · exact ⟨(503,85),by decide,erdos1011OrbitN41S10A5L9R503J85P0Witness p h⟩
  · exact ⟨(863,597),by decide,erdos1011OrbitN41S10A5L9R863J597P0Witness p h⟩
  · exact ⟨(983,597),by decide,erdos1011OrbitN41S10A5L9R983J597P0Witness p h⟩
  · exact ⟨(989,597),by decide,erdos1011OrbitN41S10A5L9R989J597P0Witness p h⟩
  · exact ⟨(991,597),by decide,erdos1011OrbitN41S10A5L9R991J597P0Witness p h⟩
  · exact ⟨(1015,597),by decide,erdos1011OrbitN41S10A5L9R1015J597P0Witness p h⟩

#print axioms erdos1011PriceN41S10A5L9BadGroup1Witness

end ProofLab.Erdos1011N41
