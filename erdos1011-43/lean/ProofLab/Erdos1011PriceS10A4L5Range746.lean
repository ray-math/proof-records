import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range746Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range746Table : List Erdos1011PriceWitness := [
  ⟨746, 2, 8, 4, 46⟩,
  ⟨746, 8, 8, 4, 46⟩,
  ⟨746, 10, 6, 6, 76⟩,
  ⟨746, 32, 8, 8, 48⟩,
  ⟨746, 34, 6, 8, 76⟩,
  ⟨746, 40, 6, 8, 76⟩,
  ⟨746, 42, 6, 8, 90⟩,
  ⟨746, 64, 8, 8, 48⟩,
  ⟨746, 66, 6, 8, 76⟩,
  ⟨746, 72, 6, 8, 76⟩,
  ⟨746, 74, 6, 8, 90⟩,
  ⟨746, 96, 6, 8, 72⟩,
  ⟨746, 98, 6, 8, 86⟩,
  ⟨746, 104, 6, 8, 86⟩,
  ⟨746, 106, 6, 8, 88⟩,
  ⟨746, 128, 8, 8, 48⟩,
  ⟨746, 130, 6, 8, 76⟩,
  ⟨746, 136, 6, 8, 76⟩,
  ⟨746, 138, 6, 8, 90⟩,
  ⟨746, 160, 6, 8, 72⟩,
  ⟨746, 162, 6, 8, 86⟩,
  ⟨746, 168, 6, 8, 86⟩,
  ⟨746, 170, 6, 8, 88⟩,
  ⟨746, 192, 6, 8, 72⟩,
  ⟨746, 194, 6, 8, 86⟩,
  ⟨746, 200, 6, 8, 86⟩,
  ⟨746, 202, 6, 8, 88⟩,
  ⟨746, 224, 4, 8, 82⟩,
  ⟨746, 226, 4, 8, 84⟩,
  ⟨746, 232, 4, 8, 84⟩,
  ⟨746, 512, 8, 8, 48⟩,
  ⟨746, 514, 6, 8, 76⟩,
  ⟨746, 520, 6, 8, 76⟩,
  ⟨746, 522, 6, 8, 90⟩,
  ⟨746, 544, 6, 8, 72⟩,
  ⟨746, 546, 6, 8, 86⟩,
  ⟨746, 552, 6, 8, 86⟩,
  ⟨746, 554, 6, 8, 88⟩,
  ⟨746, 576, 6, 8, 72⟩,
  ⟨746, 578, 6, 8, 86⟩,
  ⟨746, 584, 6, 8, 86⟩,
  ⟨746, 586, 6, 8, 88⟩,
  ⟨746, 608, 4, 8, 82⟩,
  ⟨746, 610, 4, 8, 84⟩,
  ⟨746, 616, 4, 8, 84⟩,
  ⟨746, 640, 6, 8, 72⟩,
  ⟨746, 642, 6, 8, 86⟩,
  ⟨746, 648, 6, 8, 86⟩,
  ⟨746, 650, 6, 8, 88⟩,
  ⟨746, 672, 4, 8, 82⟩,
  ⟨746, 674, 4, 8, 84⟩,
  ⟨746, 680, 4, 8, 84⟩,
  ⟨746, 704, 4, 8, 82⟩,
  ⟨746, 706, 4, 8, 84⟩,
  ⟨746, 712, 4, 8, 84⟩,
  ⟨746, 736, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range746Keys : erdos1011PriceS10A4L5Range746Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range746Domain 746 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range746Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range746Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range746 {R J : Nat}
    (hR : 746 ≤ R ∧ R < 747) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range746Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range746Keys erdos1011PriceS10A4L5Range746Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range746
