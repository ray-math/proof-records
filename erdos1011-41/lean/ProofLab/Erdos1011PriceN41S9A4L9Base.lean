import ProofLab.Erdos1011PriceWitnessTableDomain
import ProofLab.Erdos1011PriceN41S9A4L9Reps
import ProofLab.Erdos1011PriceN41S9A4L9BadGroup0

namespace ProofLab.Erdos1011N41

def erdos1011PriceN41S9A4L9Limit (R : Nat) : Nat := 2 * (55 - 17) + (if R = 511 then 1 else 3)
def erdos1011PriceN41S9A4L9Bad : List (Nat × Nat) := erdos1011PriceN41S9A4L9BadGroup0Members

theorem erdos1011PriceN41S9A4L9BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceN41S9A4L9Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceN41S9A4L9Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 9 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  change p ∈ erdos1011PriceN41S9A4L9BadGroup0Members at h
  exact erdos1011PriceN41S9A4L9BadGroup0Witness p h

#print axioms erdos1011PriceN41S9A4L9BadWitness

end ProofLab.Erdos1011N41
