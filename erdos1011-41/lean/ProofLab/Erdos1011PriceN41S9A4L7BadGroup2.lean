import ProofLab.Erdos1011PriceN41S9A4L7Reps
import ProofLab.Erdos1011OrbitN41S9A4L7R501J149P0
import ProofLab.Erdos1011OrbitN41S9A4L7R255J149P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L7BadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S9A4L7R501J149P0Members ++ (erdos1011OrbitN41S9A4L7R255J149P0Members)

theorem erdos1011PriceN41S9A4L7BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A4L7BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A4L7Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp only [erdos1011PriceN41S9A4L7BadGroup2Members,List.mem_append] at h
  rcases h with h | h
  · exact ⟨(501,149),by decide,erdos1011OrbitN41S9A4L7R501J149P0Witness p h⟩
  · exact ⟨(255,149),by decide,erdos1011OrbitN41S9A4L7R255J149P0Witness p h⟩

#print axioms erdos1011PriceN41S9A4L7BadGroup2Witness

end ProofLab.Erdos1011N41
