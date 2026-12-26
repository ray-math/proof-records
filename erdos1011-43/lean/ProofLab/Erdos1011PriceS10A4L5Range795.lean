import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range795Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range795Table : List Erdos1011PriceWitness := [
  ⟨795, 1, 8, 8, 48⟩,
  ⟨795, 2, 8, 6, 48⟩,
  ⟨795, 8, 8, 6, 48⟩,
  ⟨795, 9, 8, 8, 80⟩,
  ⟨795, 10, 8, 8, 80⟩,
  ⟨795, 16, 8, 8, 48⟩,
  ⟨795, 18, 8, 8, 80⟩,
  ⟨795, 256, 8, 8, 48⟩,
  ⟨795, 257, 8, 8, 80⟩,
  ⟨795, 258, 8, 8, 80⟩,
  ⟨795, 264, 8, 8, 80⟩,
  ⟨795, 265, 6, 8, 96⟩,
  ⟨795, 266, 8, 8, 96⟩,
  ⟨795, 272, 8, 8, 80⟩,
  ⟨795, 274, 6, 8, 96⟩,
  ⟨795, 512, 8, 8, 48⟩,
  ⟨795, 513, 8, 8, 80⟩,
  ⟨795, 514, 8, 8, 80⟩,
  ⟨795, 520, 8, 8, 80⟩,
  ⟨795, 521, 6, 8, 96⟩,
  ⟨795, 522, 8, 8, 96⟩,
  ⟨795, 528, 8, 8, 80⟩,
  ⟨795, 530, 6, 8, 96⟩,
  ⟨795, 768, 8, 8, 80⟩,
  ⟨795, 769, 6, 8, 90⟩,
  ⟨795, 770, 6, 8, 96⟩,
  ⟨795, 776, 6, 8, 96⟩,
  ⟨795, 777, 6, 8, 90⟩,
  ⟨795, 778, 6, 8, 96⟩,
  ⟨795, 784, 6, 8, 90⟩,
  ⟨795, 786, 6, 8, 90⟩,
  ⟨796, 4, 8, 8, 40⟩,
  ⟨796, 8, 8, 8, 40⟩,
  ⟨796, 16, 8, 8, 40⟩,
  ⟨796, 20, 8, 8, 64⟩,
  ⟨796, 256, 8, 8, 40⟩,
  ⟨796, 260, 8, 8, 64⟩,
  ⟨796, 264, 8, 8, 64⟩,
  ⟨796, 272, 8, 8, 64⟩,
  ⟨796, 276, 8, 8, 72⟩,
  ⟨796, 512, 8, 8, 40⟩,
  ⟨796, 516, 8, 8, 64⟩,
  ⟨796, 520, 8, 8, 64⟩,
  ⟨796, 528, 8, 8, 64⟩,
  ⟨796, 532, 8, 8, 72⟩,
  ⟨796, 768, 8, 8, 64⟩,
  ⟨796, 772, 8, 8, 72⟩,
  ⟨796, 776, 8, 8, 72⟩,
  ⟨796, 784, 8, 8, 72⟩,
  ⟨796, 788, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range795Keys : erdos1011PriceS10A4L5Range795Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range795Domain 795 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range795Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range795Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range795 {R J : Nat}
    (hR : 795 ≤ R ∧ R < 797) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range795Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range795Keys erdos1011PriceS10A4L5Range795Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range795
