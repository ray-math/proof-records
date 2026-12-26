import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range599Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range599Table : List Erdos1011PriceWitness := [
  ⟨599, 1, 8, 8, 48⟩,
  ⟨599, 2, 8, 8, 48⟩,
  ⟨599, 4, 8, 6, 48⟩,
  ⟨599, 5, 8, 8, 80⟩,
  ⟨599, 16, 8, 4, 46⟩,
  ⟨599, 17, 8, 8, 80⟩,
  ⟨599, 18, 8, 8, 80⟩,
  ⟨599, 20, 8, 6, 80⟩,
  ⟨599, 21, 6, 8, 96⟩,
  ⟨599, 64, 8, 6, 48⟩,
  ⟨599, 66, 8, 8, 80⟩,
  ⟨599, 68, 8, 8, 80⟩,
  ⟨599, 80, 8, 6, 80⟩,
  ⟨599, 82, 6, 8, 96⟩,
  ⟨599, 84, 8, 8, 96⟩,
  ⟨599, 512, 8, 8, 48⟩,
  ⟨599, 513, 6, 8, 76⟩,
  ⟨599, 514, 6, 8, 76⟩,
  ⟨599, 516, 8, 8, 80⟩,
  ⟨599, 517, 6, 8, 88⟩,
  ⟨599, 528, 8, 8, 80⟩,
  ⟨599, 529, 6, 8, 90⟩,
  ⟨599, 530, 6, 8, 90⟩,
  ⟨599, 532, 6, 8, 96⟩,
  ⟨599, 533, 6, 8, 90⟩,
  ⟨599, 576, 8, 8, 80⟩,
  ⟨599, 578, 6, 8, 88⟩,
  ⟨599, 580, 6, 8, 94⟩,
  ⟨599, 592, 6, 8, 96⟩,
  ⟨599, 594, 6, 8, 90⟩,
  ⟨599, 596, 6, 8, 96⟩,
  ⟨600, 8, 8, 8, 32⟩,
  ⟨600, 16, 8, 8, 32⟩,
  ⟨600, 64, 8, 8, 32⟩,
  ⟨600, 72, 8, 8, 48⟩,
  ⟨600, 80, 8, 8, 48⟩,
  ⟨600, 512, 8, 8, 32⟩,
  ⟨600, 520, 8, 8, 48⟩,
  ⟨600, 528, 8, 8, 48⟩,
  ⟨600, 576, 8, 8, 48⟩,
  ⟨600, 584, 8, 8, 48⟩,
  ⟨600, 592, 8, 8, 48⟩,
  ⟨601, 1, 8, 8, 40⟩,
  ⟨601, 8, 8, 8, 40⟩,
  ⟨601, 9, 8, 8, 64⟩,
  ⟨601, 16, 8, 8, 40⟩,
  ⟨601, 17, 8, 8, 64⟩,
  ⟨601, 64, 8, 8, 40⟩,
  ⟨601, 72, 8, 8, 64⟩,
  ⟨601, 80, 8, 8, 64⟩,
  ⟨601, 512, 8, 8, 40⟩,
  ⟨601, 513, 8, 8, 64⟩,
  ⟨601, 520, 8, 8, 64⟩,
  ⟨601, 521, 6, 8, 68⟩,
  ⟨601, 528, 8, 8, 64⟩,
  ⟨601, 529, 6, 8, 72⟩,
  ⟨601, 576, 8, 8, 64⟩,
  ⟨601, 584, 6, 8, 72⟩,
  ⟨601, 592, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range599Keys : erdos1011PriceS10A4L7Range599Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range599Domain 599 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range599Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range599Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range599 {R J : Nat}
    (hR : 599 ≤ R ∧ R < 602) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range599Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range599Keys erdos1011PriceS10A4L7Range599Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range599
