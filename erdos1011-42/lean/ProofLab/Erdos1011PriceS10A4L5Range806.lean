import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range806Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range806Table : List Erdos1011PriceWitness := [
  ⟨806, 2, 8, 8, 40⟩,
  ⟨806, 4, 8, 8, 40⟩,
  ⟨806, 32, 8, 8, 40⟩,
  ⟨806, 34, 8, 8, 64⟩,
  ⟨806, 36, 8, 8, 64⟩,
  ⟨806, 256, 8, 8, 40⟩,
  ⟨806, 258, 8, 8, 64⟩,
  ⟨806, 260, 8, 8, 64⟩,
  ⟨806, 288, 8, 8, 64⟩,
  ⟨806, 290, 8, 8, 72⟩,
  ⟨806, 292, 8, 8, 72⟩,
  ⟨806, 512, 8, 8, 40⟩,
  ⟨806, 514, 8, 8, 64⟩,
  ⟨806, 516, 8, 8, 64⟩,
  ⟨806, 544, 8, 8, 64⟩,
  ⟨806, 546, 8, 8, 72⟩,
  ⟨806, 548, 8, 8, 72⟩,
  ⟨806, 768, 8, 8, 64⟩,
  ⟨806, 770, 8, 8, 72⟩,
  ⟨806, 772, 8, 8, 72⟩,
  ⟨806, 800, 6, 8, 68⟩,
  ⟨806, 802, 6, 8, 60⟩,
  ⟨806, 804, 6, 8, 60⟩,
  ⟨807, 1, 8, 6, 48⟩,
  ⟨807, 2, 8, 8, 48⟩,
  ⟨807, 4, 8, 6, 48⟩,
  ⟨807, 5, 6, 8, 80⟩,
  ⟨807, 32, 8, 8, 48⟩,
  ⟨807, 33, 6, 8, 78⟩,
  ⟨807, 34, 6, 8, 76⟩,
  ⟨807, 36, 6, 8, 78⟩,
  ⟨807, 37, 6, 8, 90⟩,
  ⟨807, 256, 8, 8, 48⟩,
  ⟨807, 257, 6, 8, 78⟩,
  ⟨807, 258, 6, 8, 76⟩,
  ⟨807, 260, 6, 8, 78⟩,
  ⟨807, 261, 6, 8, 90⟩,
  ⟨807, 288, 6, 8, 76⟩,
  ⟨807, 289, 6, 8, 88⟩,
  ⟨807, 290, 6, 8, 86⟩,
  ⟨807, 292, 6, 8, 88⟩,
  ⟨807, 293, 6, 8, 88⟩,
  ⟨807, 512, 8, 8, 48⟩,
  ⟨807, 513, 6, 8, 78⟩,
  ⟨807, 514, 6, 8, 76⟩,
  ⟨807, 516, 6, 8, 78⟩,
  ⟨807, 517, 6, 8, 90⟩,
  ⟨807, 544, 6, 8, 76⟩,
  ⟨807, 545, 6, 8, 88⟩,
  ⟨807, 546, 6, 8, 86⟩,
  ⟨807, 548, 6, 8, 88⟩,
  ⟨807, 549, 6, 8, 88⟩,
  ⟨807, 768, 6, 8, 76⟩,
  ⟨807, 769, 6, 8, 88⟩,
  ⟨807, 770, 6, 8, 86⟩,
  ⟨807, 772, 6, 8, 88⟩,
  ⟨807, 773, 6, 8, 88⟩,
  ⟨807, 800, 6, 8, 86⟩,
  ⟨807, 801, 6, 8, 86⟩,
  ⟨807, 802, 4, 8, 84⟩,
  ⟨807, 804, 6, 8, 86⟩,
  ⟨808, 8, 8, 8, 32⟩,
  ⟨808, 32, 8, 8, 32⟩,
  ⟨808, 40, 8, 8, 48⟩,
  ⟨808, 256, 8, 8, 32⟩,
  ⟨808, 264, 8, 8, 48⟩,
  ⟨808, 288, 8, 8, 48⟩,
  ⟨808, 296, 8, 8, 48⟩,
  ⟨808, 512, 8, 8, 32⟩,
  ⟨808, 520, 8, 8, 48⟩,
  ⟨808, 544, 8, 8, 48⟩,
  ⟨808, 552, 8, 8, 48⟩,
  ⟨808, 768, 8, 8, 48⟩,
  ⟨808, 776, 8, 8, 48⟩,
  ⟨808, 800, 6, 8, 46⟩,
  ⟨808, 808, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range806Keys : erdos1011PriceS10A4L5Range806Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range806Domain 806 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range806Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range806Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range806 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 809) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range806Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range806Keys erdos1011PriceS10A4L5Range806Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range806
