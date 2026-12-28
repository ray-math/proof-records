import ProofLab.Erdos1011PriceN41S9A5L7Reps
import ProofLab.Erdos1011OrbitN41S9A5L7R215J149P1
import ProofLab.Erdos1011OrbitN41S9A5L7R245J149P0
import ProofLab.Erdos1011OrbitN41S9A5L7R191J149P0
import ProofLab.Erdos1011OrbitN41S9A5L7R191J149P1
import ProofLab.Erdos1011OrbitN41S9A5L7R247J149P0
import ProofLab.Erdos1011OrbitN41S9A5L7R247J149P1
import ProofLab.Erdos1011OrbitN41S9A5L7R255J149P0
import ProofLab.Erdos1011OrbitN41S9A5L7R503J405P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A5L7BadGroup1Members : List (Nat × Nat) := erdos1011OrbitN41S9A5L7R215J149P1Members ++ (erdos1011OrbitN41S9A5L7R245J149P0Members ++ (erdos1011OrbitN41S9A5L7R191J149P0Members ++ (erdos1011OrbitN41S9A5L7R191J149P1Members ++ (erdos1011OrbitN41S9A5L7R247J149P0Members ++ (erdos1011OrbitN41S9A5L7R247J149P1Members ++ (erdos1011OrbitN41S9A5L7R255J149P0Members ++ (erdos1011OrbitN41S9A5L7R503J405P0Members)))))))

theorem erdos1011PriceN41S9A5L7BadGroup1Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A5L7BadGroup1Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A5L7BadGroup1Members,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact ⟨(215,149),by decide,erdos1011OrbitN41S9A5L7R215J149P1Witness p h⟩
  · exact ⟨(245,149),by decide,erdos1011OrbitN41S9A5L7R245J149P0Witness p h⟩
  · exact ⟨(191,149),by decide,erdos1011OrbitN41S9A5L7R191J149P0Witness p h⟩
  · exact ⟨(191,149),by decide,erdos1011OrbitN41S9A5L7R191J149P1Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitN41S9A5L7R247J149P0Witness p h⟩
  · exact ⟨(247,149),by decide,erdos1011OrbitN41S9A5L7R247J149P1Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitN41S9A5L7R255J149P0Witness p h⟩
  · exact ⟨(503,405),by decide,erdos1011OrbitN41S9A5L7R503J405P0Witness p h⟩

#print axioms erdos1011PriceN41S9A5L7BadGroup1Witness

end ProofLab.Erdos1011N41
