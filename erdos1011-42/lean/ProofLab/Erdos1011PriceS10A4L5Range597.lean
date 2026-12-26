import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range597Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range597Table : List Erdos1011PriceWitness := [
  ⟨597, 1, 8, 8, 40⟩,
  ⟨597, 4, 8, 6, 40⟩,
  ⟨597, 5, 8, 8, 64⟩,
  ⟨597, 16, 8, 8, 40⟩,
  ⟨597, 20, 8, 8, 64⟩,
  ⟨597, 64, 8, 8, 40⟩,
  ⟨597, 65, 8, 8, 64⟩,
  ⟨597, 68, 8, 8, 64⟩,
  ⟨597, 69, 8, 8, 72⟩,
  ⟨597, 80, 8, 8, 64⟩,
  ⟨597, 84, 8, 8, 72⟩,
  ⟨597, 512, 8, 8, 40⟩,
  ⟨597, 513, 8, 8, 64⟩,
  ⟨597, 516, 8, 8, 64⟩,
  ⟨597, 517, 8, 8, 72⟩,
  ⟨597, 528, 8, 8, 64⟩,
  ⟨597, 532, 8, 8, 72⟩,
  ⟨597, 576, 8, 8, 64⟩,
  ⟨597, 577, 6, 8, 70⟩,
  ⟨597, 580, 8, 8, 72⟩,
  ⟨597, 581, 6, 8, 64⟩,
  ⟨597, 592, 6, 8, 70⟩,
  ⟨597, 596, 6, 8, 64⟩,
  ⟨598, 2, 8, 8, 40⟩,
  ⟨598, 4, 8, 8, 40⟩,
  ⟨598, 16, 8, 6, 40⟩,
  ⟨598, 18, 8, 8, 64⟩,
  ⟨598, 20, 8, 8, 64⟩,
  ⟨598, 64, 8, 8, 40⟩,
  ⟨598, 66, 8, 8, 64⟩,
  ⟨598, 68, 8, 8, 64⟩,
  ⟨598, 80, 8, 8, 64⟩,
  ⟨598, 82, 8, 8, 72⟩,
  ⟨598, 84, 8, 8, 72⟩,
  ⟨598, 512, 8, 8, 40⟩,
  ⟨598, 514, 8, 8, 64⟩,
  ⟨598, 516, 8, 8, 64⟩,
  ⟨598, 528, 8, 8, 64⟩,
  ⟨598, 530, 8, 8, 72⟩,
  ⟨598, 532, 8, 8, 72⟩,
  ⟨598, 576, 8, 8, 64⟩,
  ⟨598, 578, 6, 8, 70⟩,
  ⟨598, 580, 6, 8, 70⟩,
  ⟨598, 592, 8, 8, 72⟩,
  ⟨598, 594, 6, 8, 64⟩,
  ⟨598, 596, 6, 8, 64⟩,
  ⟨599, 1, 8, 8, 48⟩,
  ⟨599, 2, 8, 8, 48⟩,
  ⟨599, 4, 8, 6, 48⟩,
  ⟨599, 5, 8, 8, 80⟩,
  ⟨599, 16, 8, 6, 48⟩,
  ⟨599, 18, 8, 8, 80⟩,
  ⟨599, 20, 8, 8, 80⟩,
  ⟨599, 64, 8, 8, 48⟩,
  ⟨599, 65, 8, 8, 80⟩,
  ⟨599, 66, 8, 8, 80⟩,
  ⟨599, 68, 8, 8, 80⟩,
  ⟨599, 69, 6, 8, 96⟩,
  ⟨599, 80, 8, 8, 80⟩,
  ⟨599, 82, 6, 8, 96⟩,
  ⟨599, 84, 8, 8, 96⟩,
  ⟨599, 512, 8, 8, 48⟩,
  ⟨599, 513, 8, 8, 80⟩,
  ⟨599, 514, 8, 8, 80⟩,
  ⟨599, 516, 8, 8, 80⟩,
  ⟨599, 517, 6, 8, 96⟩,
  ⟨599, 528, 8, 8, 80⟩,
  ⟨599, 530, 6, 8, 96⟩,
  ⟨599, 532, 8, 8, 96⟩,
  ⟨599, 576, 8, 8, 80⟩,
  ⟨599, 577, 6, 8, 90⟩,
  ⟨599, 578, 6, 8, 90⟩,
  ⟨599, 580, 6, 8, 96⟩,
  ⟨599, 581, 6, 8, 90⟩,
  ⟨599, 592, 6, 8, 96⟩,
  ⟨599, 594, 6, 8, 90⟩,
  ⟨599, 596, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range597Keys : erdos1011PriceS10A4L5Range597Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range597Domain 597 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range597Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range597Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range597 {R J : Nat}
    (hR : 597 ≤ R ∧ R < 600) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range597Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range597Keys erdos1011PriceS10A4L5Range597Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range597
