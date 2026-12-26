import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range667Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range667Table : List Erdos1011PriceWitness := [
  ⟨667, 1, 8, 8, 48⟩,
  ⟨667, 2, 8, 6, 48⟩,
  ⟨667, 8, 8, 6, 48⟩,
  ⟨667, 9, 8, 8, 80⟩,
  ⟨667, 10, 8, 8, 80⟩,
  ⟨667, 16, 8, 8, 48⟩,
  ⟨667, 18, 8, 8, 80⟩,
  ⟨667, 128, 8, 8, 48⟩,
  ⟨667, 129, 8, 8, 80⟩,
  ⟨667, 130, 8, 8, 80⟩,
  ⟨667, 136, 8, 8, 80⟩,
  ⟨667, 137, 6, 8, 96⟩,
  ⟨667, 138, 8, 8, 96⟩,
  ⟨667, 144, 8, 8, 80⟩,
  ⟨667, 146, 6, 8, 96⟩,
  ⟨667, 512, 8, 8, 48⟩,
  ⟨667, 513, 8, 8, 80⟩,
  ⟨667, 514, 8, 8, 80⟩,
  ⟨667, 520, 8, 8, 80⟩,
  ⟨667, 521, 6, 8, 96⟩,
  ⟨667, 522, 8, 8, 96⟩,
  ⟨667, 528, 8, 8, 80⟩,
  ⟨667, 530, 6, 8, 96⟩,
  ⟨667, 640, 8, 8, 80⟩,
  ⟨667, 641, 6, 8, 90⟩,
  ⟨667, 642, 6, 8, 96⟩,
  ⟨667, 648, 6, 8, 96⟩,
  ⟨667, 649, 6, 8, 90⟩,
  ⟨667, 650, 6, 8, 96⟩,
  ⟨667, 656, 6, 8, 90⟩,
  ⟨667, 658, 6, 8, 90⟩,
  ⟨668, 4, 8, 8, 40⟩,
  ⟨668, 8, 8, 8, 40⟩,
  ⟨668, 16, 8, 8, 40⟩,
  ⟨668, 20, 8, 8, 64⟩,
  ⟨668, 128, 8, 8, 40⟩,
  ⟨668, 132, 8, 8, 64⟩,
  ⟨668, 136, 8, 8, 64⟩,
  ⟨668, 144, 8, 8, 64⟩,
  ⟨668, 148, 8, 8, 72⟩,
  ⟨668, 512, 8, 8, 40⟩,
  ⟨668, 516, 8, 8, 64⟩,
  ⟨668, 520, 8, 8, 64⟩,
  ⟨668, 528, 8, 8, 64⟩,
  ⟨668, 532, 8, 8, 72⟩,
  ⟨668, 640, 8, 8, 64⟩,
  ⟨668, 644, 8, 8, 72⟩,
  ⟨668, 648, 8, 8, 72⟩,
  ⟨668, 656, 8, 8, 72⟩,
  ⟨668, 660, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range667Keys : erdos1011PriceS10A4L5Range667Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range667Domain 667 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range667Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range667Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range667 {R J : Nat}
    (hR : 667 ≤ R ∧ R < 669) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range667Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range667Keys erdos1011PriceS10A4L5Range667Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range667
