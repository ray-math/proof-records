import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range693Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 6, 48⟩,
  ⟨693, 4, 8, 4, 46⟩,
  ⟨693, 5, 8, 6, 80⟩,
  ⟨693, 16, 8, 6, 48⟩,
  ⟨693, 20, 8, 6, 80⟩,
  ⟨693, 32, 8, 8, 48⟩,
  ⟨693, 33, 8, 8, 80⟩,
  ⟨693, 36, 8, 8, 80⟩,
  ⟨693, 37, 6, 8, 96⟩,
  ⟨693, 48, 8, 8, 80⟩,
  ⟨693, 52, 6, 8, 96⟩,
  ⟨693, 128, 8, 8, 48⟩,
  ⟨693, 129, 8, 8, 80⟩,
  ⟨693, 132, 8, 8, 80⟩,
  ⟨693, 133, 6, 8, 96⟩,
  ⟨693, 144, 8, 8, 80⟩,
  ⟨693, 148, 6, 8, 96⟩,
  ⟨693, 160, 6, 8, 76⟩,
  ⟨693, 161, 6, 8, 88⟩,
  ⟨693, 164, 6, 8, 90⟩,
  ⟨693, 165, 6, 8, 90⟩,
  ⟨693, 176, 6, 8, 88⟩,
  ⟨693, 180, 6, 8, 90⟩,
  ⟨693, 512, 8, 8, 48⟩,
  ⟨693, 513, 8, 8, 80⟩,
  ⟨693, 516, 8, 8, 80⟩,
  ⟨693, 517, 6, 8, 96⟩,
  ⟨693, 528, 8, 8, 80⟩,
  ⟨693, 532, 6, 8, 96⟩,
  ⟨693, 544, 6, 8, 76⟩,
  ⟨693, 545, 6, 8, 88⟩,
  ⟨693, 548, 6, 8, 90⟩,
  ⟨693, 549, 6, 8, 90⟩,
  ⟨693, 560, 6, 8, 88⟩,
  ⟨693, 564, 6, 8, 90⟩,
  ⟨693, 640, 6, 8, 76⟩,
  ⟨693, 641, 6, 8, 88⟩,
  ⟨693, 644, 6, 8, 90⟩,
  ⟨693, 645, 6, 8, 90⟩,
  ⟨693, 656, 6, 8, 88⟩,
  ⟨693, 660, 6, 8, 90⟩,
  ⟨693, 672, 4, 8, 82⟩,
  ⟨693, 673, 4, 8, 76⟩,
  ⟨693, 676, 4, 8, 84⟩,
  ⟨693, 688, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range693Keys : erdos1011PriceS10A4L5Range693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range693Domain 693 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 694) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range693Keys erdos1011PriceS10A4L5Range693Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range693
