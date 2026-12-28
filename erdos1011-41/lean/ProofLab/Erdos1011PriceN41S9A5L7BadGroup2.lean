import ProofLab.Erdos1011PriceN41S9A5L7Reps
import ProofLab.Erdos1011OrbitN41S9A5L7R511J405P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A5L7BadGroup2Members : List (Nat × Nat) := erdos1011OrbitN41S9A5L7R511J405P0Members

theorem erdos1011PriceN41S9A5L7BadGroup2Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A5L7BadGroup2Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A5L7Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  change p ∈ erdos1011OrbitN41S9A5L7R511J405P0Members at h
  exact ⟨(511,405),by decide,erdos1011OrbitN41S9A5L7R511J405P0Witness p h⟩

#print axioms erdos1011PriceN41S9A5L7BadGroup2Witness

end ProofLab.Erdos1011N41
