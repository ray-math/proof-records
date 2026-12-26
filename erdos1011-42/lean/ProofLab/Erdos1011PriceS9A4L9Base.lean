import ProofLab.Erdos1011ConcreteRelabel
import ProofLab.Erdos1011PriceWitnessTableDomain

def erdos1011PriceS9A4L9Limit (R : Nat) : Nat := 2 * (57 - 17) + (if R = 511 then 1 else 3)
def erdos1011PriceS9A4L9Bad : List (Nat × Nat) := []
def erdos1011PriceS9A4L9Reps : List (Nat × Nat) := []

theorem erdos1011PriceS9A4L9BadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS9A4L9Bad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS9A4L9Reps ∧ ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 9 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 9 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = q.1 ∧ erdos1011RelabelMask 9 π p.2 = q.2 := by
  simp [erdos1011PriceS9A4L9Bad] at h

#print axioms erdos1011PriceS9A4L9BadWitness
