import ProofLab.Erdos1011PriceN41S10A5L9Reps
import ProofLab.Erdos1011OrbitN41S10A5L9R223J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R351J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R247J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R471J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R855J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R477J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R981J85P0
import ProofLab.Erdos1011OrbitN41S10A5L9R255J85P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A5L9BadGroup0Members : List (Nat × Nat) := erdos1011OrbitN41S10A5L9R223J85P0Members ++ (erdos1011OrbitN41S10A5L9R351J85P0Members ++ (erdos1011OrbitN41S10A5L9R247J85P0Members ++ (erdos1011OrbitN41S10A5L9R471J85P0Members ++ (erdos1011OrbitN41S10A5L9R855J85P0Members ++ (erdos1011OrbitN41S10A5L9R477J85P0Members ++ (erdos1011OrbitN41S10A5L9R981J85P0Members ++ (erdos1011OrbitN41S10A5L9R255J85P0Members)))))))

theorem erdos1011PriceN41S10A5L9BadGroup0Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L9BadGroup0Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A5L9Reps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 9 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S10A5L9BadGroup0Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(223,85),by decide,erdos1011OrbitN41S10A5L9R223J85P0Witness p h⟩
  · exact ⟨(351,85),by decide,erdos1011OrbitN41S10A5L9R351J85P0Witness p h⟩
  · exact ⟨(247,85),by decide,erdos1011OrbitN41S10A5L9R247J85P0Witness p h⟩
  · exact ⟨(471,85),by decide,erdos1011OrbitN41S10A5L9R471J85P0Witness p h⟩
  · exact ⟨(855,85),by decide,erdos1011OrbitN41S10A5L9R855J85P0Witness p h⟩
  · exact ⟨(477,85),by decide,erdos1011OrbitN41S10A5L9R477J85P0Witness p h⟩
  · exact ⟨(981,85),by decide,erdos1011OrbitN41S10A5L9R981J85P0Witness p h⟩
  · exact ⟨(255,85),by decide,erdos1011OrbitN41S10A5L9R255J85P0Witness p h⟩

#print axioms erdos1011PriceN41S10A5L9BadGroup0Witness

end ProofLab.Erdos1011N41
