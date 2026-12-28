import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range693Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 4, 46⟩,
  ⟨693, 4, 8, 4, 46⟩,
  ⟨693, 5, 8, 6, 76⟩,
  ⟨693, 16, 8, 6, 48⟩,
  ⟨693, 17, 8, 6, 78⟩,
  ⟨693, 20, 8, 6, 80⟩,
  ⟨693, 21, 6, 6, 96⟩,
  ⟨693, 32, 8, 6, 48⟩,
  ⟨693, 33, 8, 6, 80⟩,
  ⟨693, 36, 8, 6, 78⟩,
  ⟨693, 37, 6, 6, 96⟩,
  ⟨693, 128, 8, 8, 48⟩,
  ⟨693, 129, 6, 8, 76⟩,
  ⟨693, 132, 6, 8, 76⟩,
  ⟨693, 133, 6, 8, 90⟩,
  ⟨693, 144, 6, 8, 74⟩,
  ⟨693, 145, 6, 8, 88⟩,
  ⟨693, 148, 6, 8, 88⟩,
  ⟨693, 149, 6, 8, 90⟩,
  ⟨693, 160, 6, 8, 74⟩,
  ⟨693, 161, 6, 8, 88⟩,
  ⟨693, 164, 6, 8, 88⟩,
  ⟨693, 165, 6, 8, 90⟩,
  ⟨693, 512, 8, 8, 48⟩,
  ⟨693, 513, 6, 8, 76⟩,
  ⟨693, 516, 6, 8, 76⟩,
  ⟨693, 517, 6, 8, 90⟩,
  ⟨693, 528, 6, 8, 74⟩,
  ⟨693, 529, 6, 8, 88⟩,
  ⟨693, 532, 6, 8, 88⟩,
  ⟨693, 533, 6, 8, 90⟩,
  ⟨693, 544, 6, 8, 74⟩,
  ⟨693, 545, 6, 8, 88⟩,
  ⟨693, 548, 6, 8, 88⟩,
  ⟨693, 549, 6, 8, 90⟩,
  ⟨693, 640, 6, 8, 68⟩,
  ⟨693, 641, 4, 8, 82⟩,
  ⟨693, 644, 4, 8, 82⟩,
  ⟨693, 645, 4, 8, 84⟩,
  ⟨693, 656, 4, 8, 74⟩,
  ⟨693, 657, 4, 8, 76⟩,
  ⟨693, 660, 4, 8, 76⟩,
  ⟨693, 672, 4, 8, 74⟩,
  ⟨693, 673, 4, 8, 76⟩,
  ⟨693, 676, 4, 8, 76⟩,
  ⟨694, 2, 6, 6, 48⟩,
  ⟨694, 4, 8, 6, 46⟩,
  ⟨694, 16, 8, 6, 46⟩,
  ⟨694, 18, 6, 6, 74⟩,
  ⟨694, 20, 6, 6, 76⟩,
  ⟨694, 32, 6, 6, 48⟩,
  ⟨694, 34, 6, 8, 72⟩,
  ⟨694, 36, 6, 6, 74⟩,
  ⟨694, 128, 6, 8, 46⟩,
  ⟨694, 130, 6, 8, 70⟩,
  ⟨694, 132, 6, 8, 72⟩,
  ⟨694, 144, 6, 8, 72⟩,
  ⟨694, 146, 6, 8, 84⟩,
  ⟨694, 148, 6, 8, 86⟩,
  ⟨694, 160, 6, 8, 70⟩,
  ⟨694, 162, 6, 8, 82⟩,
  ⟨694, 164, 6, 8, 84⟩,
  ⟨694, 512, 6, 8, 46⟩,
  ⟨694, 514, 6, 8, 70⟩,
  ⟨694, 516, 6, 8, 72⟩,
  ⟨694, 528, 6, 8, 72⟩,
  ⟨694, 530, 6, 8, 84⟩,
  ⟨694, 532, 6, 8, 86⟩,
  ⟨694, 544, 6, 8, 70⟩,
  ⟨694, 546, 6, 8, 82⟩,
  ⟨694, 548, 6, 8, 84⟩,
  ⟨694, 640, 6, 8, 68⟩,
  ⟨694, 642, 4, 8, 78⟩,
  ⟨694, 644, 6, 8, 82⟩,
  ⟨694, 656, 6, 8, 82⟩,
  ⟨694, 658, 4, 8, 78⟩,
  ⟨694, 660, 4, 8, 84⟩,
  ⟨694, 672, 4, 8, 78⟩,
  ⟨694, 674, 4, 8, 72⟩,
  ⟨694, 676, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range693Keys : erdos1011PriceS10A4L7Range693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range693Domain 693 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range693Keys erdos1011PriceS10A4L7Range693Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range693
