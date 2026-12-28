import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range542Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range542Table : List Erdos1011PriceWitness := [
  ⟨542, 2, 8, 8, 40⟩,
  ⟨542, 4, 8, 8, 40⟩,
  ⟨542, 8, 8, 8, 40⟩,
  ⟨542, 10, 8, 8, 64⟩,
  ⟨542, 16, 8, 8, 40⟩,
  ⟨542, 18, 8, 8, 64⟩,
  ⟨542, 20, 8, 8, 64⟩,
  ⟨542, 512, 8, 8, 40⟩,
  ⟨542, 514, 8, 8, 64⟩,
  ⟨542, 516, 8, 8, 64⟩,
  ⟨542, 520, 8, 8, 64⟩,
  ⟨542, 522, 8, 8, 72⟩,
  ⟨542, 528, 8, 8, 64⟩,
  ⟨542, 530, 8, 8, 72⟩,
  ⟨542, 532, 8, 8, 72⟩,
  ⟨543, 1, 8, 8, 48⟩,
  ⟨543, 2, 8, 8, 48⟩,
  ⟨543, 4, 8, 8, 48⟩,
  ⟨543, 5, 8, 8, 80⟩,
  ⟨543, 8, 8, 8, 48⟩,
  ⟨543, 9, 8, 8, 80⟩,
  ⟨543, 10, 8, 8, 80⟩,
  ⟨543, 16, 8, 8, 48⟩,
  ⟨543, 18, 8, 8, 80⟩,
  ⟨543, 20, 8, 8, 80⟩,
  ⟨543, 512, 8, 8, 48⟩,
  ⟨543, 513, 8, 8, 80⟩,
  ⟨543, 514, 8, 8, 80⟩,
  ⟨543, 516, 8, 8, 80⟩,
  ⟨543, 517, 8, 8, 96⟩,
  ⟨543, 520, 8, 8, 80⟩,
  ⟨543, 521, 8, 8, 96⟩,
  ⟨543, 522, 8, 8, 96⟩,
  ⟨543, 528, 8, 8, 80⟩,
  ⟨543, 530, 8, 8, 96⟩,
  ⟨543, 532, 8, 8, 96⟩,
  ⟨544, 32, 8, 8, 16⟩,
  ⟨544, 512, 8, 8, 16⟩,
  ⟨544, 544, 0, 8, 16⟩,
  ⟨545, 1, 8, 8, 24⟩,
  ⟨545, 32, 8, 8, 24⟩,
  ⟨545, 33, 8, 8, 32⟩,
  ⟨545, 512, 8, 8, 24⟩,
  ⟨545, 513, 8, 8, 32⟩,
  ⟨545, 544, 8, 8, 32⟩,
  ⟨545, 545, 0, 8, 24⟩,
  ⟨546, 2, 8, 8, 24⟩,
  ⟨546, 32, 8, 8, 24⟩,
  ⟨546, 34, 8, 8, 32⟩,
  ⟨546, 512, 8, 8, 24⟩,
  ⟨546, 514, 8, 8, 32⟩,
  ⟨546, 544, 8, 8, 32⟩,
  ⟨546, 546, 0, 8, 24⟩,
  ⟨547, 1, 8, 8, 32⟩,
  ⟨547, 2, 8, 8, 32⟩,
  ⟨547, 32, 8, 8, 32⟩,
  ⟨547, 33, 8, 8, 48⟩,
  ⟨547, 34, 8, 8, 48⟩,
  ⟨547, 512, 8, 8, 32⟩,
  ⟨547, 513, 8, 8, 48⟩,
  ⟨547, 514, 8, 8, 48⟩,
  ⟨547, 544, 8, 8, 48⟩,
  ⟨547, 545, 8, 8, 48⟩,
  ⟨547, 546, 8, 8, 48⟩,
  ⟨548, 4, 8, 8, 24⟩,
  ⟨548, 32, 8, 8, 24⟩,
  ⟨548, 36, 8, 8, 32⟩,
  ⟨548, 512, 8, 8, 24⟩,
  ⟨548, 516, 8, 8, 32⟩,
  ⟨548, 544, 8, 8, 32⟩,
  ⟨548, 548, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range542Keys : erdos1011PriceS10A4L5Range542Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range542Domain 542 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range542Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range542Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range542 {R J : Nat}
    (hR : 542 ≤ R ∧ R < 549) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range542Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range542Keys erdos1011PriceS10A4L5Range542Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range542
