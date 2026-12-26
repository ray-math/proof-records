import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range599Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range599Table : List Erdos1011PriceWitness := [
  ⟨599, 1, 8, 8, 54⟩,
  ⟨599, 2, 8, 8, 54⟩,
  ⟨599, 4, 8, 6, 54⟩,
  ⟨599, 5, 8, 8, 88⟩,
  ⟨599, 16, 8, 4, 52⟩,
  ⟨599, 17, 8, 8, 86⟩,
  ⟨599, 18, 8, 8, 86⟩,
  ⟨599, 20, 8, 6, 86⟩,
  ⟨599, 21, 8, 8, 106⟩,
  ⟨599, 64, 8, 6, 54⟩,
  ⟨599, 66, 8, 8, 88⟩,
  ⟨599, 68, 8, 8, 86⟩,
  ⟨599, 80, 8, 6, 86⟩,
  ⟨599, 82, 8, 8, 106⟩,
  ⟨599, 84, 8, 8, 104⟩,
  ⟨599, 512, 8, 8, 54⟩,
  ⟨599, 513, 6, 10, 84⟩,
  ⟨599, 514, 6, 10, 84⟩,
  ⟨599, 516, 8, 8, 88⟩,
  ⟨599, 517, 6, 10, 98⟩,
  ⟨599, 528, 8, 8, 86⟩,
  ⟨599, 529, 6, 10, 100⟩,
  ⟨599, 530, 6, 10, 100⟩,
  ⟨599, 532, 8, 8, 106⟩,
  ⟨599, 533, 6, 10, 102⟩,
  ⟨599, 576, 8, 8, 88⟩,
  ⟨599, 578, 6, 10, 98⟩,
  ⟨599, 580, 8, 10, 106⟩,
  ⟨599, 592, 8, 8, 106⟩,
  ⟨599, 594, 6, 10, 102⟩,
  ⟨599, 596, 8, 10, 108⟩,
  ⟨600, 8, 10, 10, 40⟩,
  ⟨600, 16, 10, 8, 40⟩,
  ⟨600, 64, 10, 8, 38⟩,
  ⟨600, 72, 10, 10, 60⟩,
  ⟨600, 80, 10, 10, 60⟩,
  ⟨600, 512, 8, 10, 40⟩,
  ⟨600, 520, 8, 10, 54⟩,
  ⟨600, 528, 8, 10, 56⟩,
  ⟨600, 576, 8, 10, 58⟩,
  ⟨600, 584, 8, 10, 56⟩,
  ⟨600, 592, 8, 10, 58⟩,
  ⟨601, 1, 8, 8, 48⟩,
  ⟨601, 8, 8, 8, 48⟩,
  ⟨601, 9, 8, 10, 72⟩,
  ⟨601, 16, 8, 8, 48⟩,
  ⟨601, 17, 8, 8, 74⟩,
  ⟨601, 64, 8, 8, 48⟩,
  ⟨601, 72, 8, 8, 74⟩,
  ⟨601, 80, 8, 8, 76⟩,
  ⟨601, 512, 8, 10, 46⟩,
  ⟨601, 513, 8, 10, 70⟩,
  ⟨601, 520, 8, 10, 70⟩,
  ⟨601, 521, 6, 10, 74⟩,
  ⟨601, 528, 8, 10, 72⟩,
  ⟨601, 529, 8, 10, 80⟩,
  ⟨601, 576, 8, 10, 72⟩,
  ⟨601, 584, 8, 10, 80⟩,
  ⟨601, 592, 8, 10, 82⟩]

theorem erdos1011PriceS10A5L7Range599Keys : erdos1011PriceS10A5L7Range599Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range599Domain 599 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range599Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range599Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range599 {R J : Nat}
    (hR : 599 ≤ R ∧ R < 602) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range599Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range599Keys erdos1011PriceS10A5L7Range599Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range599
