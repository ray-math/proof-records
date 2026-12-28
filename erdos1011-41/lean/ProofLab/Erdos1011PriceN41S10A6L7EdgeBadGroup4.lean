import ProofLab.Erdos1011PriceN41S10A6L7EdgeReps
import ProofLab.Erdos1011OrbitN41S10A6L7EdgeR1023J917P0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S10A6L7EdgeBadGroup4Members : List (Nat × Nat) := erdos1011OrbitN41S10A6L7EdgeR1023J917P0Members

theorem erdos1011PriceN41S10A6L7EdgeBadGroup4Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L7EdgeBadGroup4Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S10A6L7EdgeReps ∧ ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = q.1 ∧ erdos1011RelabelMask 10 π p.2 = q.2 := by
  change p ∈ erdos1011OrbitN41S10A6L7EdgeR1023J917P0Members at h
  exact ⟨(1023,917),by decide,erdos1011OrbitN41S10A6L7EdgeR1023J917P0Witness p h⟩

#print axioms erdos1011PriceN41S10A6L7EdgeBadGroup4Witness

end ProofLab.Erdos1011N41
