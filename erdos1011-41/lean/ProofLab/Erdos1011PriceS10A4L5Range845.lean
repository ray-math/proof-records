import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range845Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range845Table : List Erdos1011PriceWitness := [
  ⟨845, 1, 8, 4, 46⟩,
  ⟨845, 4, 8, 6, 48⟩,
  ⟨845, 5, 8, 6, 80⟩,
  ⟨845, 8, 8, 6, 48⟩,
  ⟨845, 9, 8, 6, 80⟩,
  ⟨845, 64, 8, 8, 48⟩,
  ⟨845, 65, 8, 8, 80⟩,
  ⟨845, 68, 8, 8, 80⟩,
  ⟨845, 69, 6, 8, 96⟩,
  ⟨845, 72, 8, 8, 80⟩,
  ⟨845, 73, 6, 8, 96⟩,
  ⟨845, 256, 8, 8, 48⟩,
  ⟨845, 257, 8, 8, 80⟩,
  ⟨845, 260, 8, 8, 80⟩,
  ⟨845, 261, 6, 8, 96⟩,
  ⟨845, 264, 8, 8, 80⟩,
  ⟨845, 265, 6, 8, 96⟩,
  ⟨845, 320, 6, 8, 76⟩,
  ⟨845, 321, 6, 8, 90⟩,
  ⟨845, 324, 6, 8, 88⟩,
  ⟨845, 325, 6, 8, 90⟩,
  ⟨845, 328, 6, 8, 88⟩,
  ⟨845, 329, 6, 8, 90⟩,
  ⟨845, 512, 8, 8, 48⟩,
  ⟨845, 513, 8, 8, 80⟩,
  ⟨845, 516, 8, 8, 80⟩,
  ⟨845, 517, 6, 8, 96⟩,
  ⟨845, 520, 8, 8, 80⟩,
  ⟨845, 521, 6, 8, 96⟩,
  ⟨845, 576, 6, 8, 76⟩,
  ⟨845, 577, 6, 8, 90⟩,
  ⟨845, 580, 6, 8, 88⟩,
  ⟨845, 581, 6, 8, 90⟩,
  ⟨845, 584, 6, 8, 88⟩,
  ⟨845, 585, 6, 8, 90⟩,
  ⟨845, 768, 6, 8, 76⟩,
  ⟨845, 769, 6, 8, 90⟩,
  ⟨845, 772, 6, 8, 88⟩,
  ⟨845, 773, 6, 8, 90⟩,
  ⟨845, 776, 6, 8, 88⟩,
  ⟨845, 777, 6, 8, 90⟩,
  ⟨845, 832, 4, 8, 82⟩,
  ⟨845, 833, 4, 8, 84⟩,
  ⟨845, 836, 4, 8, 76⟩,
  ⟨845, 840, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range845Keys : erdos1011PriceS10A4L5Range845Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range845Domain 845 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range845Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range845Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range845 {R J : Nat}
    (hR : 845 ≤ R ∧ R < 846) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range845Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range845Keys erdos1011PriceS10A4L5Range845Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range845
