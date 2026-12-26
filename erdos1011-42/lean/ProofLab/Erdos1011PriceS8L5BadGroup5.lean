import ProofLab.Erdos1011PriceS8L5Reps
import ProofLab.Erdos1011OrbitS8L5R255J229P0

def erdos1011PriceS8L5BadGroup5Members : List (Nat × Nat) := erdos1011OrbitS8L5R255J229P0Members

theorem erdos1011PriceS8L5BadGroup5Witness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L5BadGroup5Members) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L5Reps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  change p ∈ erdos1011OrbitS8L5R255J229P0Members at h
  exact ⟨(255,229),by decide,erdos1011OrbitS8L5R255J229P0Witness p h⟩

#print axioms erdos1011PriceS8L5BadGroup5Witness
