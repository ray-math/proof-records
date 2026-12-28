import ProofLab.Erdos1011PriceWitnessTableDomain

namespace ProofLab.Erdos1011N41

/-- Recheck only the numerical threshold and bad-pair membership of an
    already verified table of semantic price witnesses. -/
theorem price_witness_recheck
    {U : List Nat} {oldLimit newLimit : Nat → Nat}
    {oldBad newBad : List (Nat × Nat)} {table : List Erdos1011PriceWitness}
    (hOld : erdos1011PriceCheckWitnesses U oldLimit oldBad table = true)
    (hBudget : table.all (fun w => decide (w.bound ≤ newLimit w.R ∨
        (w.R,w.J) ∈ newBad)) = true) :
    erdos1011PriceCheckWitnesses U newLimit newBad table = true := by
  unfold erdos1011PriceCheckWitnesses at hOld ⊢
  apply List.all_eq_true.mpr
  intro w hw
  have hold := of_decide_eq_true (List.all_eq_true.mp hOld w hw)
  have hbudget := of_decide_eq_true (List.all_eq_true.mp hBudget w hw)
  exact decide_eq_true ⟨hold.1, hold.2.1, hold.2.2.1, hbudget⟩

#print axioms price_witness_recheck
end ProofLab.Erdos1011N41
