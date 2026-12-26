import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range750Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range750Table : List Erdos1011PriceWitness := [
  ⟨750, 2, 6, 4, 42⟩,
  ⟨750, 4, 6, 6, 42⟩,
  ⟨750, 8, 6, 4, 42⟩,
  ⟨750, 10, 4, 6, 72⟩,
  ⟨750, 32, 6, 6, 42⟩,
  ⟨750, 34, 4, 6, 72⟩,
  ⟨750, 36, 4, 6, 72⟩,
  ⟨750, 40, 4, 6, 72⟩,
  ⟨750, 42, 4, 6, 88⟩,
  ⟨750, 64, 6, 6, 42⟩,
  ⟨750, 66, 4, 6, 72⟩,
  ⟨750, 68, 4, 6, 72⟩,
  ⟨750, 72, 4, 6, 72⟩,
  ⟨750, 74, 4, 6, 88⟩,
  ⟨750, 96, 4, 6, 72⟩,
  ⟨750, 98, 4, 8, 86⟩,
  ⟨750, 100, 4, 8, 84⟩,
  ⟨750, 104, 4, 8, 86⟩,
  ⟨750, 106, 4, 8, 92⟩,
  ⟨750, 128, 6, 6, 42⟩,
  ⟨750, 130, 4, 6, 72⟩,
  ⟨750, 132, 4, 6, 72⟩,
  ⟨750, 136, 4, 6, 72⟩,
  ⟨750, 138, 4, 6, 88⟩,
  ⟨750, 160, 4, 6, 72⟩,
  ⟨750, 162, 4, 8, 86⟩,
  ⟨750, 164, 4, 8, 84⟩,
  ⟨750, 168, 4, 8, 86⟩,
  ⟨750, 170, 4, 8, 92⟩,
  ⟨750, 192, 4, 6, 72⟩,
  ⟨750, 194, 4, 8, 86⟩,
  ⟨750, 196, 4, 8, 84⟩,
  ⟨750, 200, 4, 8, 86⟩,
  ⟨750, 202, 4, 8, 92⟩,
  ⟨750, 224, 4, 8, 84⟩,
  ⟨750, 226, 4, 8, 90⟩,
  ⟨750, 228, 4, 8, 88⟩,
  ⟨750, 232, 4, 8, 90⟩,
  ⟨750, 512, 6, 6, 42⟩,
  ⟨750, 514, 4, 6, 72⟩,
  ⟨750, 516, 4, 6, 72⟩,
  ⟨750, 520, 4, 6, 72⟩,
  ⟨750, 522, 4, 6, 88⟩,
  ⟨750, 544, 4, 6, 72⟩,
  ⟨750, 546, 4, 8, 86⟩,
  ⟨750, 548, 4, 8, 84⟩,
  ⟨750, 552, 4, 8, 86⟩,
  ⟨750, 554, 4, 8, 92⟩,
  ⟨750, 576, 4, 6, 72⟩,
  ⟨750, 578, 4, 8, 86⟩,
  ⟨750, 580, 4, 8, 84⟩,
  ⟨750, 584, 4, 8, 86⟩,
  ⟨750, 586, 4, 8, 92⟩,
  ⟨750, 608, 4, 8, 84⟩,
  ⟨750, 610, 4, 8, 90⟩,
  ⟨750, 612, 4, 8, 88⟩,
  ⟨750, 616, 4, 8, 90⟩,
  ⟨750, 640, 4, 6, 72⟩,
  ⟨750, 642, 4, 8, 86⟩,
  ⟨750, 644, 4, 8, 84⟩,
  ⟨750, 648, 4, 8, 86⟩,
  ⟨750, 650, 4, 8, 92⟩,
  ⟨750, 672, 4, 8, 84⟩,
  ⟨750, 674, 4, 8, 90⟩,
  ⟨750, 676, 4, 8, 88⟩,
  ⟨750, 680, 4, 8, 90⟩,
  ⟨750, 704, 4, 8, 84⟩,
  ⟨750, 706, 4, 8, 90⟩,
  ⟨750, 708, 4, 8, 88⟩,
  ⟨750, 712, 4, 8, 90⟩,
  ⟨750, 736, 3, 8, 87⟩]

theorem erdos1011PriceS10A4L5Range750Keys : erdos1011PriceS10A4L5Range750Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range750Domain 750 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range750Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range750Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range750 {R J : Nat}
    (hR : 750 ≤ R ∧ R < 751) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range750Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range750Keys erdos1011PriceS10A4L5Range750Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range750
