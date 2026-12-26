import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range634Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range634Table : List Erdos1011PriceWitness := [
  ⟨634, 2, 8, 4, 46⟩,
  ⟨634, 8, 8, 6, 48⟩,
  ⟨634, 10, 8, 6, 80⟩,
  ⟨634, 16, 8, 6, 48⟩,
  ⟨634, 18, 8, 6, 80⟩,
  ⟨634, 32, 8, 8, 48⟩,
  ⟨634, 34, 8, 8, 80⟩,
  ⟨634, 40, 8, 8, 80⟩,
  ⟨634, 42, 6, 8, 96⟩,
  ⟨634, 48, 8, 8, 80⟩,
  ⟨634, 50, 6, 8, 96⟩,
  ⟨634, 64, 8, 8, 48⟩,
  ⟨634, 66, 8, 8, 80⟩,
  ⟨634, 72, 8, 8, 80⟩,
  ⟨634, 74, 6, 8, 96⟩,
  ⟨634, 80, 8, 8, 80⟩,
  ⟨634, 82, 6, 8, 96⟩,
  ⟨634, 96, 6, 8, 76⟩,
  ⟨634, 98, 6, 8, 90⟩,
  ⟨634, 104, 6, 8, 88⟩,
  ⟨634, 106, 6, 8, 90⟩,
  ⟨634, 112, 6, 8, 88⟩,
  ⟨634, 114, 6, 8, 90⟩,
  ⟨634, 512, 8, 8, 48⟩,
  ⟨634, 514, 8, 8, 80⟩,
  ⟨634, 520, 8, 8, 80⟩,
  ⟨634, 522, 6, 8, 96⟩,
  ⟨634, 528, 8, 8, 80⟩,
  ⟨634, 530, 6, 8, 96⟩,
  ⟨634, 544, 6, 8, 76⟩,
  ⟨634, 546, 6, 8, 90⟩,
  ⟨634, 552, 6, 8, 88⟩,
  ⟨634, 554, 6, 8, 90⟩,
  ⟨634, 560, 6, 8, 88⟩,
  ⟨634, 562, 6, 8, 90⟩,
  ⟨634, 576, 6, 8, 76⟩,
  ⟨634, 578, 6, 8, 90⟩,
  ⟨634, 584, 6, 8, 88⟩,
  ⟨634, 586, 6, 8, 90⟩,
  ⟨634, 592, 6, 8, 88⟩,
  ⟨634, 594, 6, 8, 90⟩,
  ⟨634, 608, 4, 8, 82⟩,
  ⟨634, 610, 4, 8, 84⟩,
  ⟨634, 616, 4, 8, 76⟩,
  ⟨634, 624, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range634Keys : erdos1011PriceS10A4L5Range634Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range634Domain 634 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range634Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range634Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range634 {R J : Nat}
    (hR : 634 ≤ R ∧ R < 635) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range634Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range634Keys erdos1011PriceS10A4L5Range634Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range634
