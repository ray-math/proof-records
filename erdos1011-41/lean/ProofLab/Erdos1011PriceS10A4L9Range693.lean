import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range693Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 4, 46⟩,
  ⟨693, 4, 8, 4, 46⟩,
  ⟨693, 5, 6, 6, 72⟩,
  ⟨693, 16, 6, 6, 48⟩,
  ⟨693, 17, 6, 6, 72⟩,
  ⟨693, 20, 6, 6, 74⟩,
  ⟨693, 21, 6, 6, 88⟩,
  ⟨693, 32, 6, 6, 48⟩,
  ⟨693, 33, 6, 6, 72⟩,
  ⟨693, 36, 6, 6, 72⟩,
  ⟨693, 37, 6, 6, 84⟩,
  ⟨693, 128, 8, 4, 46⟩,
  ⟨693, 129, 6, 6, 72⟩,
  ⟨693, 132, 6, 4, 72⟩,
  ⟨693, 133, 6, 6, 84⟩,
  ⟨693, 144, 6, 6, 72⟩,
  ⟨693, 145, 6, 6, 84⟩,
  ⟨693, 148, 6, 6, 86⟩,
  ⟨693, 149, 6, 6, 90⟩,
  ⟨693, 160, 6, 6, 74⟩,
  ⟨693, 161, 6, 6, 88⟩,
  ⟨693, 164, 6, 6, 86⟩,
  ⟨693, 165, 6, 6, 90⟩,
  ⟨693, 512, 6, 8, 42⟩,
  ⟨693, 513, 6, 8, 68⟩,
  ⟨693, 516, 6, 8, 68⟩,
  ⟨693, 517, 4, 8, 82⟩,
  ⟨693, 528, 4, 8, 64⟩,
  ⟨693, 529, 4, 8, 74⟩,
  ⟨693, 532, 4, 8, 74⟩,
  ⟨693, 533, 4, 8, 76⟩,
  ⟨693, 544, 4, 8, 64⟩,
  ⟨693, 545, 4, 8, 74⟩,
  ⟨693, 548, 4, 8, 74⟩,
  ⟨693, 549, 4, 8, 76⟩,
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
  ⟨694, 2, 6, 6, 42⟩,
  ⟨694, 4, 6, 6, 42⟩,
  ⟨694, 16, 6, 6, 42⟩,
  ⟨694, 18, 6, 6, 68⟩,
  ⟨694, 20, 6, 6, 70⟩,
  ⟨694, 32, 6, 6, 42⟩,
  ⟨694, 34, 6, 6, 68⟩,
  ⟨694, 36, 6, 6, 66⟩,
  ⟨694, 128, 6, 4, 42⟩,
  ⟨694, 130, 6, 6, 66⟩,
  ⟨694, 132, 6, 6, 66⟩,
  ⟨694, 144, 6, 6, 66⟩,
  ⟨694, 146, 6, 6, 80⟩,
  ⟨694, 148, 6, 6, 84⟩,
  ⟨694, 160, 6, 6, 68⟩,
  ⟨694, 162, 6, 8, 82⟩,
  ⟨694, 164, 6, 6, 82⟩,
  ⟨694, 512, 6, 8, 40⟩,
  ⟨694, 514, 4, 8, 62⟩,
  ⟨694, 516, 6, 8, 66⟩,
  ⟨694, 528, 6, 8, 66⟩,
  ⟨694, 530, 4, 8, 70⟩,
  ⟨694, 532, 4, 8, 76⟩,
  ⟨694, 544, 6, 8, 66⟩,
  ⟨694, 546, 4, 8, 70⟩,
  ⟨694, 548, 4, 8, 76⟩,
  ⟨694, 640, 6, 8, 66⟩,
  ⟨694, 642, 4, 8, 72⟩,
  ⟨694, 644, 4, 8, 78⟩,
  ⟨694, 656, 4, 8, 78⟩,
  ⟨694, 658, 4, 8, 72⟩,
  ⟨694, 660, 4, 8, 78⟩,
  ⟨694, 672, 4, 8, 78⟩,
  ⟨694, 674, 4, 8, 72⟩,
  ⟨694, 676, 4, 8, 78⟩]

theorem erdos1011PriceS10A4L9Range693Keys : erdos1011PriceS10A4L9Range693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range693Domain 693 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 695) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range693Keys erdos1011PriceS10A4L9Range693Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range693
