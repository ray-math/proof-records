import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range843Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range843Table : List Erdos1011PriceWitness := [
  ⟨843, 1, 8, 6, 48⟩,
  ⟨843, 2, 8, 6, 48⟩,
  ⟨843, 8, 8, 4, 46⟩,
  ⟨843, 9, 8, 6, 80⟩,
  ⟨843, 10, 8, 6, 80⟩,
  ⟨843, 64, 8, 8, 48⟩,
  ⟨843, 65, 8, 8, 80⟩,
  ⟨843, 66, 8, 8, 80⟩,
  ⟨843, 72, 8, 8, 80⟩,
  ⟨843, 73, 6, 8, 96⟩,
  ⟨843, 74, 6, 8, 96⟩,
  ⟨843, 256, 8, 8, 48⟩,
  ⟨843, 257, 8, 8, 80⟩,
  ⟨843, 258, 8, 8, 80⟩,
  ⟨843, 264, 8, 8, 80⟩,
  ⟨843, 265, 6, 8, 96⟩,
  ⟨843, 266, 6, 8, 96⟩,
  ⟨843, 320, 6, 8, 76⟩,
  ⟨843, 321, 6, 8, 88⟩,
  ⟨843, 322, 6, 8, 88⟩,
  ⟨843, 328, 6, 8, 90⟩,
  ⟨843, 329, 6, 8, 90⟩,
  ⟨843, 330, 6, 8, 90⟩,
  ⟨843, 512, 8, 8, 48⟩,
  ⟨843, 513, 8, 8, 80⟩,
  ⟨843, 514, 8, 8, 80⟩,
  ⟨843, 520, 8, 8, 80⟩,
  ⟨843, 521, 6, 8, 96⟩,
  ⟨843, 522, 6, 8, 96⟩,
  ⟨843, 576, 6, 8, 76⟩,
  ⟨843, 577, 6, 8, 88⟩,
  ⟨843, 578, 6, 8, 88⟩,
  ⟨843, 584, 6, 8, 90⟩,
  ⟨843, 585, 6, 8, 90⟩,
  ⟨843, 586, 6, 8, 90⟩,
  ⟨843, 768, 6, 8, 76⟩,
  ⟨843, 769, 6, 8, 88⟩,
  ⟨843, 770, 6, 8, 88⟩,
  ⟨843, 776, 6, 8, 90⟩,
  ⟨843, 777, 6, 8, 90⟩,
  ⟨843, 778, 6, 8, 90⟩,
  ⟨843, 832, 4, 8, 82⟩,
  ⟨843, 833, 4, 8, 76⟩,
  ⟨843, 834, 4, 8, 76⟩,
  ⟨843, 840, 4, 8, 84⟩,
  ⟨844, 4, 8, 8, 40⟩,
  ⟨844, 8, 8, 8, 40⟩,
  ⟨844, 64, 8, 8, 40⟩,
  ⟨844, 68, 8, 8, 64⟩,
  ⟨844, 72, 8, 8, 64⟩,
  ⟨844, 256, 8, 8, 40⟩,
  ⟨844, 260, 8, 8, 64⟩,
  ⟨844, 264, 8, 8, 64⟩,
  ⟨844, 320, 8, 8, 64⟩,
  ⟨844, 324, 8, 8, 72⟩,
  ⟨844, 328, 8, 8, 72⟩,
  ⟨844, 512, 8, 8, 40⟩,
  ⟨844, 516, 8, 8, 64⟩,
  ⟨844, 520, 8, 8, 64⟩,
  ⟨844, 576, 8, 8, 64⟩,
  ⟨844, 580, 8, 8, 72⟩,
  ⟨844, 584, 8, 8, 72⟩,
  ⟨844, 768, 8, 8, 64⟩,
  ⟨844, 772, 8, 8, 72⟩,
  ⟨844, 776, 8, 8, 72⟩,
  ⟨844, 832, 6, 8, 68⟩,
  ⟨844, 836, 6, 8, 60⟩,
  ⟨844, 840, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range843Keys : erdos1011PriceS10A4L5Range843Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range843Domain 843 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range843Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range843Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range843 {R J : Nat}
    (hR : 843 ≤ R ∧ R < 845) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range843Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range843Keys erdos1011PriceS10A4L5Range843Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range843
