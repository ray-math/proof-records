import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range811Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range811Table : List Erdos1011PriceWitness := [
  ⟨811, 1, 8, 6, 48⟩,
  ⟨811, 2, 8, 6, 48⟩,
  ⟨811, 8, 8, 4, 46⟩,
  ⟨811, 9, 8, 6, 78⟩,
  ⟨811, 10, 8, 6, 80⟩,
  ⟨811, 32, 8, 4, 46⟩,
  ⟨811, 33, 8, 6, 80⟩,
  ⟨811, 34, 8, 6, 78⟩,
  ⟨811, 40, 8, 6, 76⟩,
  ⟨811, 41, 6, 6, 96⟩,
  ⟨811, 42, 6, 6, 96⟩,
  ⟨811, 256, 8, 8, 48⟩,
  ⟨811, 257, 6, 8, 74⟩,
  ⟨811, 258, 6, 8, 74⟩,
  ⟨811, 264, 6, 8, 76⟩,
  ⟨811, 265, 6, 8, 88⟩,
  ⟨811, 266, 6, 8, 88⟩,
  ⟨811, 288, 6, 8, 76⟩,
  ⟨811, 289, 6, 8, 88⟩,
  ⟨811, 290, 6, 8, 88⟩,
  ⟨811, 296, 6, 8, 90⟩,
  ⟨811, 297, 6, 8, 90⟩,
  ⟨811, 298, 6, 8, 90⟩,
  ⟨811, 512, 8, 8, 48⟩,
  ⟨811, 513, 6, 8, 74⟩,
  ⟨811, 514, 6, 8, 74⟩,
  ⟨811, 520, 6, 8, 76⟩,
  ⟨811, 521, 6, 8, 88⟩,
  ⟨811, 522, 6, 8, 88⟩,
  ⟨811, 544, 6, 8, 76⟩,
  ⟨811, 545, 6, 8, 88⟩,
  ⟨811, 546, 6, 8, 88⟩,
  ⟨811, 552, 6, 8, 90⟩,
  ⟨811, 553, 6, 8, 90⟩,
  ⟨811, 554, 6, 8, 90⟩,
  ⟨811, 768, 6, 8, 68⟩,
  ⟨811, 769, 4, 8, 74⟩,
  ⟨811, 770, 4, 8, 74⟩,
  ⟨811, 776, 4, 8, 82⟩,
  ⟨811, 777, 4, 8, 76⟩,
  ⟨811, 778, 4, 8, 76⟩,
  ⟨811, 800, 4, 8, 82⟩,
  ⟨811, 801, 4, 8, 76⟩,
  ⟨811, 802, 4, 8, 76⟩,
  ⟨811, 808, 4, 8, 84⟩,
  ⟨812, 4, 8, 8, 40⟩,
  ⟨812, 8, 8, 6, 40⟩,
  ⟨812, 32, 8, 6, 38⟩,
  ⟨812, 36, 8, 8, 64⟩,
  ⟨812, 40, 8, 8, 64⟩,
  ⟨812, 256, 8, 8, 40⟩,
  ⟨812, 260, 6, 8, 64⟩,
  ⟨812, 264, 8, 8, 64⟩,
  ⟨812, 288, 8, 8, 64⟩,
  ⟨812, 292, 6, 8, 72⟩,
  ⟨812, 296, 8, 8, 72⟩,
  ⟨812, 512, 8, 8, 40⟩,
  ⟨812, 516, 6, 8, 64⟩,
  ⟨812, 520, 8, 8, 64⟩,
  ⟨812, 544, 8, 8, 64⟩,
  ⟨812, 548, 6, 8, 72⟩,
  ⟨812, 552, 8, 8, 72⟩,
  ⟨812, 768, 6, 8, 58⟩,
  ⟨812, 772, 6, 8, 62⟩,
  ⟨812, 776, 6, 8, 64⟩,
  ⟨812, 800, 6, 8, 66⟩,
  ⟨812, 804, 6, 8, 58⟩,
  ⟨812, 808, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range811Keys : erdos1011PriceS10A4L7Range811Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range811Domain 811 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range811Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range811Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range811 {R J : Nat}
    (hR : 811 ≤ R ∧ R < 813) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range811Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range811Keys erdos1011PriceS10A4L7Range811Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range811
