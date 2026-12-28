import ProofLab.Erdos1011PriceN41FreshS8L7Reps
import ProofLab.Erdos1011OrbitN41FreshS8L7R245J149P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R191J149P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R247J149P0
import ProofLab.Erdos1011OrbitN41FreshS8L7R255J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41FreshS8L7BadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41FreshS8L7R245J149P0Members ++ (erdos1011OrbitN41FreshS8L7R191J149P0Members ++ (erdos1011OrbitN41FreshS8L7R247J149P0Members ++ (erdos1011OrbitN41FreshS8L7R255J149P0Members)))

theorem erdos1011PriceN41FreshS8L7BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41FreshS8L7BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41FreshS8L7Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceN41FreshS8L7BadGroup2Members,List.mem_append] at h
  rcases h with h | h | h | h
  · exact ⟨(245,149),by decide,erdos1011OrbitN41FreshS8L7R245J149P0Witness p h⟩
  · exact ⟨(191,149),by decide,erdos1011OrbitN41FreshS8L7R191J149P0Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitN41FreshS8L7R247J149P0Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitN41FreshS8L7R255J149P0Witness p h⟩

#print axioms erdos1011PriceN41FreshS8L7BadGroup2Witness

end ProofLab.Erdos1011N41
