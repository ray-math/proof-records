import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range811Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range811Table : List Erdos1011PriceWitness := [
  ⟨811, 1, 8, 6, 48⟩,
  ⟨811, 2, 8, 6, 48⟩,
  ⟨811, 8, 8, 4, 46⟩,
  ⟨811, 9, 8, 6, 80⟩,
  ⟨811, 10, 8, 6, 80⟩,
  ⟨811, 32, 8, 8, 48⟩,
  ⟨811, 33, 8, 8, 80⟩,
  ⟨811, 34, 8, 8, 80⟩,
  ⟨811, 40, 8, 8, 80⟩,
  ⟨811, 41, 6, 8, 96⟩,
  ⟨811, 42, 6, 8, 96⟩,
  ⟨811, 256, 8, 8, 48⟩,
  ⟨811, 257, 8, 8, 80⟩,
  ⟨811, 258, 8, 8, 80⟩,
  ⟨811, 264, 8, 8, 80⟩,
  ⟨811, 265, 6, 8, 96⟩,
  ⟨811, 266, 6, 8, 96⟩,
  ⟨811, 288, 6, 8, 76⟩,
  ⟨811, 289, 6, 8, 88⟩,
  ⟨811, 290, 6, 8, 88⟩,
  ⟨811, 296, 6, 8, 90⟩,
  ⟨811, 297, 6, 8, 90⟩,
  ⟨811, 298, 6, 8, 90⟩,
  ⟨811, 512, 8, 8, 48⟩,
  ⟨811, 513, 8, 8, 80⟩,
  ⟨811, 514, 8, 8, 80⟩,
  ⟨811, 520, 8, 8, 80⟩,
  ⟨811, 521, 6, 8, 96⟩,
  ⟨811, 522, 6, 8, 96⟩,
  ⟨811, 544, 6, 8, 76⟩,
  ⟨811, 545, 6, 8, 88⟩,
  ⟨811, 546, 6, 8, 88⟩,
  ⟨811, 552, 6, 8, 90⟩,
  ⟨811, 553, 6, 8, 90⟩,
  ⟨811, 554, 6, 8, 90⟩,
  ⟨811, 768, 6, 8, 76⟩,
  ⟨811, 769, 6, 8, 88⟩,
  ⟨811, 770, 6, 8, 88⟩,
  ⟨811, 776, 6, 8, 90⟩,
  ⟨811, 777, 6, 8, 90⟩,
  ⟨811, 778, 6, 8, 90⟩,
  ⟨811, 800, 4, 8, 82⟩,
  ⟨811, 801, 4, 8, 76⟩,
  ⟨811, 802, 4, 8, 76⟩,
  ⟨811, 808, 4, 8, 84⟩,
  ⟨812, 4, 8, 8, 40⟩,
  ⟨812, 8, 8, 8, 40⟩,
  ⟨812, 32, 8, 8, 40⟩,
  ⟨812, 36, 8, 8, 64⟩,
  ⟨812, 40, 8, 8, 64⟩,
  ⟨812, 256, 8, 8, 40⟩,
  ⟨812, 260, 8, 8, 64⟩,
  ⟨812, 264, 8, 8, 64⟩,
  ⟨812, 288, 8, 8, 64⟩,
  ⟨812, 292, 8, 8, 72⟩,
  ⟨812, 296, 8, 8, 72⟩,
  ⟨812, 512, 8, 8, 40⟩,
  ⟨812, 516, 8, 8, 64⟩,
  ⟨812, 520, 8, 8, 64⟩,
  ⟨812, 544, 8, 8, 64⟩,
  ⟨812, 548, 8, 8, 72⟩,
  ⟨812, 552, 8, 8, 72⟩,
  ⟨812, 768, 8, 8, 64⟩,
  ⟨812, 772, 8, 8, 72⟩,
  ⟨812, 776, 8, 8, 72⟩,
  ⟨812, 800, 6, 8, 68⟩,
  ⟨812, 804, 6, 8, 60⟩,
  ⟨812, 808, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range811Keys : erdos1011PriceS10A4L5Range811Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range811Domain 811 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range811Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range811Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range811 {R J : Nat}
    (hR : 811 ≤ R ∧ R < 813) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range811Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range811Keys erdos1011PriceS10A4L5Range811Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range811
