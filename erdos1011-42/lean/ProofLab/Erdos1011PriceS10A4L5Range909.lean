import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range909Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range909Table : List Erdos1011PriceWitness := [
  ⟨909, 1, 8, 4, 46⟩,
  ⟨909, 4, 8, 6, 48⟩,
  ⟨909, 5, 8, 6, 80⟩,
  ⟨909, 8, 8, 6, 48⟩,
  ⟨909, 9, 8, 6, 80⟩,
  ⟨909, 128, 8, 8, 48⟩,
  ⟨909, 129, 8, 8, 80⟩,
  ⟨909, 132, 8, 8, 80⟩,
  ⟨909, 133, 6, 8, 96⟩,
  ⟨909, 136, 8, 8, 80⟩,
  ⟨909, 137, 6, 8, 96⟩,
  ⟨909, 256, 8, 8, 48⟩,
  ⟨909, 257, 8, 8, 80⟩,
  ⟨909, 260, 8, 8, 80⟩,
  ⟨909, 261, 6, 8, 96⟩,
  ⟨909, 264, 8, 8, 80⟩,
  ⟨909, 265, 6, 8, 96⟩,
  ⟨909, 384, 6, 8, 76⟩,
  ⟨909, 385, 6, 8, 90⟩,
  ⟨909, 388, 6, 8, 88⟩,
  ⟨909, 389, 6, 8, 90⟩,
  ⟨909, 392, 6, 8, 88⟩,
  ⟨909, 393, 6, 8, 90⟩,
  ⟨909, 512, 8, 8, 48⟩,
  ⟨909, 513, 8, 8, 80⟩,
  ⟨909, 516, 8, 8, 80⟩,
  ⟨909, 517, 6, 8, 96⟩,
  ⟨909, 520, 8, 8, 80⟩,
  ⟨909, 521, 6, 8, 96⟩,
  ⟨909, 640, 6, 8, 76⟩,
  ⟨909, 641, 6, 8, 90⟩,
  ⟨909, 644, 6, 8, 88⟩,
  ⟨909, 645, 6, 8, 90⟩,
  ⟨909, 648, 6, 8, 88⟩,
  ⟨909, 649, 6, 8, 90⟩,
  ⟨909, 768, 6, 8, 76⟩,
  ⟨909, 769, 6, 8, 90⟩,
  ⟨909, 772, 6, 8, 88⟩,
  ⟨909, 773, 6, 8, 90⟩,
  ⟨909, 776, 6, 8, 88⟩,
  ⟨909, 777, 6, 8, 90⟩,
  ⟨909, 896, 4, 8, 82⟩,
  ⟨909, 897, 4, 8, 84⟩,
  ⟨909, 900, 4, 8, 76⟩,
  ⟨909, 904, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range909Keys : erdos1011PriceS10A4L5Range909Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range909Domain 909 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range909Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range909Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range909 {R J : Nat}
    (hR : 909 ≤ R ∧ R < 910) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range909Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range909Keys erdos1011PriceS10A4L5Range909Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range909
