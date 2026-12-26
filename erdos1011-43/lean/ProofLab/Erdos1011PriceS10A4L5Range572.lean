import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range572Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range572Table : List Erdos1011PriceWitness := [
  ⟨572, 4, 8, 8, 40⟩,
  ⟨572, 8, 8, 8, 40⟩,
  ⟨572, 16, 8, 8, 40⟩,
  ⟨572, 20, 8, 8, 64⟩,
  ⟨572, 32, 8, 8, 40⟩,
  ⟨572, 36, 8, 8, 64⟩,
  ⟨572, 40, 8, 8, 64⟩,
  ⟨572, 48, 8, 8, 64⟩,
  ⟨572, 52, 8, 8, 72⟩,
  ⟨572, 512, 8, 8, 40⟩,
  ⟨572, 516, 8, 8, 64⟩,
  ⟨572, 520, 8, 8, 64⟩,
  ⟨572, 528, 8, 8, 64⟩,
  ⟨572, 532, 8, 8, 72⟩,
  ⟨572, 544, 8, 8, 64⟩,
  ⟨572, 548, 8, 8, 72⟩,
  ⟨572, 552, 8, 8, 72⟩,
  ⟨572, 560, 8, 8, 72⟩,
  ⟨572, 564, 8, 8, 64⟩,
  ⟨573, 1, 8, 6, 48⟩,
  ⟨573, 4, 8, 6, 48⟩,
  ⟨573, 5, 8, 8, 80⟩,
  ⟨573, 8, 8, 8, 48⟩,
  ⟨573, 9, 8, 8, 80⟩,
  ⟨573, 16, 8, 8, 48⟩,
  ⟨573, 20, 8, 8, 80⟩,
  ⟨573, 32, 8, 8, 48⟩,
  ⟨573, 33, 8, 8, 80⟩,
  ⟨573, 36, 8, 8, 80⟩,
  ⟨573, 37, 8, 8, 96⟩,
  ⟨573, 40, 8, 8, 80⟩,
  ⟨573, 41, 6, 8, 96⟩,
  ⟨573, 48, 8, 8, 80⟩,
  ⟨573, 52, 6, 8, 96⟩,
  ⟨573, 512, 8, 8, 48⟩,
  ⟨573, 513, 8, 8, 80⟩,
  ⟨573, 516, 8, 8, 80⟩,
  ⟨573, 517, 8, 8, 96⟩,
  ⟨573, 520, 8, 8, 80⟩,
  ⟨573, 521, 6, 8, 96⟩,
  ⟨573, 528, 8, 8, 80⟩,
  ⟨573, 532, 6, 8, 96⟩,
  ⟨573, 544, 8, 8, 80⟩,
  ⟨573, 545, 6, 8, 96⟩,
  ⟨573, 548, 6, 8, 96⟩,
  ⟨573, 549, 6, 8, 96⟩,
  ⟨573, 552, 6, 8, 90⟩,
  ⟨573, 553, 6, 8, 90⟩,
  ⟨573, 560, 6, 8, 90⟩,
  ⟨573, 564, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range572Keys : erdos1011PriceS10A4L5Range572Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range572Domain 572 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range572Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range572Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range572 {R J : Nat}
    (hR : 572 ≤ R ∧ R < 574) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range572Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range572Keys erdos1011PriceS10A4L5Range572Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range572
