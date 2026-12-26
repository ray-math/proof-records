import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range599Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range599Table : List Erdos1011PriceWitness := [
  ⟨599, 1, 6, 6, 46⟩,
  ⟨599, 2, 6, 8, 44⟩,
  ⟨599, 4, 6, 6, 46⟩,
  ⟨599, 5, 6, 6, 72⟩,
  ⟨599, 16, 6, 4, 44⟩,
  ⟨599, 17, 6, 6, 70⟩,
  ⟨599, 18, 6, 6, 70⟩,
  ⟨599, 20, 6, 6, 70⟩,
  ⟨599, 21, 6, 6, 86⟩,
  ⟨599, 64, 6, 4, 46⟩,
  ⟨599, 65, 6, 6, 70⟩,
  ⟨599, 66, 6, 8, 70⟩,
  ⟨599, 68, 6, 6, 70⟩,
  ⟨599, 69, 6, 6, 84⟩,
  ⟨599, 80, 6, 4, 70⟩,
  ⟨599, 81, 6, 6, 82⟩,
  ⟨599, 82, 6, 8, 84⟩,
  ⟨599, 84, 6, 6, 84⟩,
  ⟨599, 85, 6, 8, 88⟩,
  ⟨599, 512, 6, 8, 44⟩,
  ⟨599, 513, 6, 8, 70⟩,
  ⟨599, 514, 4, 8, 68⟩,
  ⟨599, 516, 6, 8, 70⟩,
  ⟨599, 517, 4, 8, 84⟩,
  ⟨599, 528, 6, 6, 70⟩,
  ⟨599, 529, 6, 8, 84⟩,
  ⟨599, 530, 4, 8, 80⟩,
  ⟨599, 532, 6, 8, 84⟩,
  ⟨599, 533, 4, 8, 90⟩,
  ⟨599, 576, 6, 8, 70⟩,
  ⟨599, 577, 4, 8, 84⟩,
  ⟨599, 578, 4, 8, 80⟩,
  ⟨599, 580, 6, 8, 84⟩,
  ⟨599, 581, 4, 8, 86⟩,
  ⟨599, 592, 6, 8, 84⟩,
  ⟨599, 593, 6, 8, 86⟩,
  ⟨599, 594, 4, 8, 86⟩,
  ⟨599, 596, 6, 8, 88⟩,
  ⟨599, 597, 6, 8, 84⟩,
  ⟨600, 8, 8, 8, 34⟩,
  ⟨600, 16, 8, 6, 34⟩,
  ⟨600, 64, 8, 6, 32⟩,
  ⟨600, 72, 8, 8, 50⟩,
  ⟨600, 80, 8, 8, 50⟩,
  ⟨600, 512, 8, 8, 34⟩,
  ⟨600, 520, 6, 10, 46⟩,
  ⟨600, 528, 6, 8, 50⟩,
  ⟨600, 576, 6, 8, 50⟩,
  ⟨600, 584, 6, 10, 50⟩,
  ⟨600, 592, 6, 10, 54⟩,
  ⟨601, 1, 8, 6, 40⟩,
  ⟨601, 8, 8, 8, 40⟩,
  ⟨601, 9, 6, 8, 60⟩,
  ⟨601, 16, 8, 6, 38⟩,
  ⟨601, 17, 6, 6, 64⟩,
  ⟨601, 64, 8, 6, 38⟩,
  ⟨601, 65, 6, 6, 62⟩,
  ⟨601, 72, 6, 8, 62⟩,
  ⟨601, 73, 6, 8, 68⟩,
  ⟨601, 80, 8, 6, 64⟩,
  ⟨601, 81, 6, 8, 72⟩,
  ⟨601, 512, 6, 8, 38⟩,
  ⟨601, 513, 6, 8, 58⟩,
  ⟨601, 520, 6, 8, 58⟩,
  ⟨601, 521, 4, 10, 66⟩,
  ⟨601, 528, 6, 8, 58⟩,
  ⟨601, 529, 6, 8, 68⟩,
  ⟨601, 576, 6, 8, 58⟩,
  ⟨601, 577, 6, 8, 66⟩,
  ⟨601, 584, 6, 8, 68⟩,
  ⟨601, 585, 4, 10, 64⟩,
  ⟨601, 592, 6, 8, 70⟩,
  ⟨601, 593, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range599Keys : erdos1011PriceS10A5L9Range599Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range599Domain 599 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range599Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range599Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range599 {R J : Nat}
    (hR : 599 ≤ R ∧ R < 602) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range599Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range599Keys erdos1011PriceS10A5L9Range599Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range599
