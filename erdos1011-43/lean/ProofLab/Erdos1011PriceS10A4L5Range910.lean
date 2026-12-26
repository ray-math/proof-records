import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range910Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range910Table : List Erdos1011PriceWitness := [
  ⟨910, 2, 8, 6, 48⟩,
  ⟨910, 4, 8, 8, 48⟩,
  ⟨910, 8, 8, 6, 48⟩,
  ⟨910, 10, 6, 8, 80⟩,
  ⟨910, 128, 8, 8, 48⟩,
  ⟨910, 130, 6, 8, 78⟩,
  ⟨910, 132, 6, 8, 76⟩,
  ⟨910, 136, 6, 8, 78⟩,
  ⟨910, 138, 6, 8, 90⟩,
  ⟨910, 256, 8, 8, 48⟩,
  ⟨910, 258, 6, 8, 78⟩,
  ⟨910, 260, 6, 8, 76⟩,
  ⟨910, 264, 6, 8, 78⟩,
  ⟨910, 266, 6, 8, 90⟩,
  ⟨910, 384, 6, 8, 76⟩,
  ⟨910, 386, 6, 8, 88⟩,
  ⟨910, 388, 6, 8, 86⟩,
  ⟨910, 392, 6, 8, 88⟩,
  ⟨910, 394, 6, 8, 88⟩,
  ⟨910, 512, 8, 8, 48⟩,
  ⟨910, 514, 6, 8, 78⟩,
  ⟨910, 516, 6, 8, 76⟩,
  ⟨910, 520, 6, 8, 78⟩,
  ⟨910, 522, 6, 8, 90⟩,
  ⟨910, 640, 6, 8, 76⟩,
  ⟨910, 642, 6, 8, 88⟩,
  ⟨910, 644, 6, 8, 86⟩,
  ⟨910, 648, 6, 8, 88⟩,
  ⟨910, 650, 6, 8, 88⟩,
  ⟨910, 768, 6, 8, 76⟩,
  ⟨910, 770, 6, 8, 88⟩,
  ⟨910, 772, 6, 8, 86⟩,
  ⟨910, 776, 6, 8, 88⟩,
  ⟨910, 778, 6, 8, 88⟩,
  ⟨910, 896, 6, 8, 86⟩,
  ⟨910, 898, 6, 8, 86⟩,
  ⟨910, 900, 4, 8, 84⟩,
  ⟨910, 904, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range910Keys : erdos1011PriceS10A4L5Range910Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range910Domain 910 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range910Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range910Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range910 {R J : Nat}
    (hR : 910 ≤ R ∧ R < 911) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range910Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range910Keys erdos1011PriceS10A4L5Range910Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range910
