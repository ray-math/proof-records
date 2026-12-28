import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range614Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range614Table : List Erdos1011PriceWitness := [
  ⟨614, 2, 8, 8, 40⟩,
  ⟨614, 4, 8, 8, 40⟩,
  ⟨614, 32, 8, 8, 40⟩,
  ⟨614, 34, 8, 8, 64⟩,
  ⟨614, 36, 8, 8, 64⟩,
  ⟨614, 64, 8, 8, 40⟩,
  ⟨614, 66, 8, 8, 64⟩,
  ⟨614, 68, 8, 8, 64⟩,
  ⟨614, 96, 8, 8, 64⟩,
  ⟨614, 98, 8, 8, 72⟩,
  ⟨614, 100, 8, 8, 72⟩,
  ⟨614, 512, 8, 8, 40⟩,
  ⟨614, 514, 8, 8, 64⟩,
  ⟨614, 516, 8, 8, 64⟩,
  ⟨614, 544, 8, 8, 64⟩,
  ⟨614, 546, 8, 8, 72⟩,
  ⟨614, 548, 8, 8, 72⟩,
  ⟨614, 576, 8, 8, 64⟩,
  ⟨614, 578, 8, 8, 72⟩,
  ⟨614, 580, 8, 8, 72⟩,
  ⟨614, 608, 6, 8, 68⟩,
  ⟨614, 610, 6, 8, 60⟩,
  ⟨614, 612, 6, 8, 60⟩,
  ⟨615, 1, 8, 6, 48⟩,
  ⟨615, 2, 8, 8, 48⟩,
  ⟨615, 4, 8, 6, 48⟩,
  ⟨615, 5, 6, 8, 80⟩,
  ⟨615, 32, 8, 8, 48⟩,
  ⟨615, 33, 6, 8, 78⟩,
  ⟨615, 34, 6, 8, 76⟩,
  ⟨615, 36, 6, 8, 78⟩,
  ⟨615, 37, 6, 8, 90⟩,
  ⟨615, 64, 8, 8, 48⟩,
  ⟨615, 65, 6, 8, 78⟩,
  ⟨615, 66, 6, 8, 76⟩,
  ⟨615, 68, 6, 8, 78⟩,
  ⟨615, 69, 6, 8, 90⟩,
  ⟨615, 96, 6, 8, 76⟩,
  ⟨615, 97, 6, 8, 88⟩,
  ⟨615, 98, 6, 8, 86⟩,
  ⟨615, 100, 6, 8, 88⟩,
  ⟨615, 101, 6, 8, 88⟩,
  ⟨615, 512, 8, 8, 48⟩,
  ⟨615, 513, 6, 8, 78⟩,
  ⟨615, 514, 6, 8, 76⟩,
  ⟨615, 516, 6, 8, 78⟩,
  ⟨615, 517, 6, 8, 90⟩,
  ⟨615, 544, 6, 8, 76⟩,
  ⟨615, 545, 6, 8, 88⟩,
  ⟨615, 546, 6, 8, 86⟩,
  ⟨615, 548, 6, 8, 88⟩,
  ⟨615, 549, 6, 8, 88⟩,
  ⟨615, 576, 6, 8, 76⟩,
  ⟨615, 577, 6, 8, 88⟩,
  ⟨615, 578, 6, 8, 86⟩,
  ⟨615, 580, 6, 8, 88⟩,
  ⟨615, 581, 6, 8, 88⟩,
  ⟨615, 608, 6, 8, 86⟩,
  ⟨615, 609, 6, 8, 86⟩,
  ⟨615, 610, 4, 8, 84⟩,
  ⟨615, 612, 6, 8, 86⟩,
  ⟨616, 8, 8, 8, 32⟩,
  ⟨616, 32, 8, 8, 32⟩,
  ⟨616, 40, 8, 8, 48⟩,
  ⟨616, 64, 8, 8, 32⟩,
  ⟨616, 72, 8, 8, 48⟩,
  ⟨616, 96, 8, 8, 48⟩,
  ⟨616, 104, 8, 8, 48⟩,
  ⟨616, 512, 8, 8, 32⟩,
  ⟨616, 520, 8, 8, 48⟩,
  ⟨616, 544, 8, 8, 48⟩,
  ⟨616, 552, 8, 8, 48⟩,
  ⟨616, 576, 8, 8, 48⟩,
  ⟨616, 584, 8, 8, 48⟩,
  ⟨616, 608, 6, 8, 46⟩,
  ⟨616, 616, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range614Keys : erdos1011PriceS10A4L5Range614Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range614Domain 614 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range614Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range614Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range614 {R J : Nat}
    (hR : 614 ≤ R ∧ R < 617) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range614Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range614Keys erdos1011PriceS10A4L5Range614Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range614
