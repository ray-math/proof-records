import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range661Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 8, 8, 40⟩,
  ⟨661, 4, 8, 6, 40⟩,
  ⟨661, 5, 8, 8, 64⟩,
  ⟨661, 16, 8, 8, 40⟩,
  ⟨661, 20, 8, 8, 64⟩,
  ⟨661, 128, 8, 8, 40⟩,
  ⟨661, 129, 8, 8, 64⟩,
  ⟨661, 132, 8, 8, 64⟩,
  ⟨661, 133, 8, 8, 72⟩,
  ⟨661, 144, 8, 8, 64⟩,
  ⟨661, 148, 8, 8, 72⟩,
  ⟨661, 512, 8, 8, 40⟩,
  ⟨661, 513, 8, 8, 64⟩,
  ⟨661, 516, 8, 8, 64⟩,
  ⟨661, 517, 8, 8, 72⟩,
  ⟨661, 528, 8, 8, 64⟩,
  ⟨661, 532, 8, 8, 72⟩,
  ⟨661, 640, 8, 8, 64⟩,
  ⟨661, 641, 6, 8, 70⟩,
  ⟨661, 644, 8, 8, 72⟩,
  ⟨661, 645, 6, 8, 64⟩,
  ⟨661, 656, 6, 8, 70⟩,
  ⟨661, 660, 6, 8, 64⟩,
  ⟨662, 2, 8, 8, 40⟩,
  ⟨662, 4, 8, 8, 40⟩,
  ⟨662, 16, 8, 6, 40⟩,
  ⟨662, 18, 8, 8, 64⟩,
  ⟨662, 20, 8, 8, 64⟩,
  ⟨662, 128, 8, 8, 40⟩,
  ⟨662, 130, 8, 8, 64⟩,
  ⟨662, 132, 8, 8, 64⟩,
  ⟨662, 144, 8, 8, 64⟩,
  ⟨662, 146, 8, 8, 72⟩,
  ⟨662, 148, 8, 8, 72⟩,
  ⟨662, 512, 8, 8, 40⟩,
  ⟨662, 514, 8, 8, 64⟩,
  ⟨662, 516, 8, 8, 64⟩,
  ⟨662, 528, 8, 8, 64⟩,
  ⟨662, 530, 8, 8, 72⟩,
  ⟨662, 532, 8, 8, 72⟩,
  ⟨662, 640, 8, 8, 64⟩,
  ⟨662, 642, 6, 8, 70⟩,
  ⟨662, 644, 6, 8, 70⟩,
  ⟨662, 656, 8, 8, 72⟩,
  ⟨662, 658, 6, 8, 64⟩,
  ⟨662, 660, 6, 8, 64⟩,
  ⟨663, 1, 8, 8, 48⟩,
  ⟨663, 2, 8, 8, 48⟩,
  ⟨663, 4, 8, 6, 48⟩,
  ⟨663, 5, 8, 8, 80⟩,
  ⟨663, 16, 8, 6, 48⟩,
  ⟨663, 18, 8, 8, 80⟩,
  ⟨663, 20, 8, 8, 80⟩,
  ⟨663, 128, 8, 8, 48⟩,
  ⟨663, 129, 8, 8, 80⟩,
  ⟨663, 130, 8, 8, 80⟩,
  ⟨663, 132, 8, 8, 80⟩,
  ⟨663, 133, 6, 8, 96⟩,
  ⟨663, 144, 8, 8, 80⟩,
  ⟨663, 146, 6, 8, 96⟩,
  ⟨663, 148, 8, 8, 96⟩,
  ⟨663, 512, 8, 8, 48⟩,
  ⟨663, 513, 8, 8, 80⟩,
  ⟨663, 514, 8, 8, 80⟩,
  ⟨663, 516, 8, 8, 80⟩,
  ⟨663, 517, 6, 8, 96⟩,
  ⟨663, 528, 8, 8, 80⟩,
  ⟨663, 530, 6, 8, 96⟩,
  ⟨663, 532, 8, 8, 96⟩,
  ⟨663, 640, 8, 8, 80⟩,
  ⟨663, 641, 6, 8, 90⟩,
  ⟨663, 642, 6, 8, 90⟩,
  ⟨663, 644, 6, 8, 96⟩,
  ⟨663, 645, 6, 8, 90⟩,
  ⟨663, 656, 6, 8, 96⟩,
  ⟨663, 658, 6, 8, 90⟩,
  ⟨663, 660, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L5Range661Keys : erdos1011PriceS10A4L5Range661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range661Domain 661 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 664) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range661Keys erdos1011PriceS10A4L5Range661Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range661
