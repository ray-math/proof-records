import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range120Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 8, 8, 32⟩,
  ⟨120, 16, 8, 8, 32⟩,
  ⟨120, 32, 8, 8, 32⟩,
  ⟨120, 40, 8, 8, 48⟩,
  ⟨120, 48, 8, 8, 48⟩,
  ⟨120, 64, 8, 8, 32⟩,
  ⟨120, 72, 8, 8, 48⟩,
  ⟨120, 80, 8, 8, 48⟩,
  ⟨120, 96, 8, 8, 48⟩,
  ⟨120, 104, 8, 8, 48⟩,
  ⟨120, 112, 8, 8, 48⟩,
  ⟨121, 1, 8, 8, 40⟩,
  ⟨121, 8, 8, 8, 40⟩,
  ⟨121, 9, 8, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 8, 8, 64⟩,
  ⟨121, 40, 8, 8, 64⟩,
  ⟨121, 41, 8, 8, 72⟩,
  ⟨121, 48, 8, 8, 64⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 65, 8, 8, 64⟩,
  ⟨121, 72, 8, 8, 64⟩,
  ⟨121, 73, 8, 8, 72⟩,
  ⟨121, 80, 8, 8, 64⟩,
  ⟨121, 96, 8, 8, 64⟩,
  ⟨121, 97, 8, 8, 72⟩,
  ⟨121, 104, 8, 8, 72⟩,
  ⟨121, 105, 8, 8, 64⟩,
  ⟨121, 112, 8, 8, 72⟩,
  ⟨122, 2, 8, 6, 40⟩,
  ⟨122, 8, 8, 8, 40⟩,
  ⟨122, 10, 8, 8, 64⟩,
  ⟨122, 16, 8, 8, 40⟩,
  ⟨122, 18, 8, 8, 64⟩,
  ⟨122, 32, 8, 8, 40⟩,
  ⟨122, 34, 8, 8, 64⟩,
  ⟨122, 40, 8, 8, 64⟩,
  ⟨122, 42, 8, 8, 72⟩,
  ⟨122, 48, 8, 8, 64⟩,
  ⟨122, 50, 8, 8, 72⟩,
  ⟨122, 64, 8, 8, 40⟩,
  ⟨122, 66, 8, 8, 64⟩,
  ⟨122, 72, 8, 8, 64⟩,
  ⟨122, 74, 8, 8, 72⟩,
  ⟨122, 80, 8, 8, 64⟩,
  ⟨122, 82, 8, 8, 72⟩,
  ⟨122, 96, 8, 8, 64⟩,
  ⟨122, 98, 8, 8, 72⟩,
  ⟨122, 104, 6, 8, 70⟩,
  ⟨122, 106, 6, 8, 64⟩,
  ⟨122, 112, 6, 8, 70⟩,
  ⟨122, 114, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range120Keys : erdos1011PriceS10A4L5Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range120Domain 120 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range120Keys erdos1011PriceS10A4L5Range120Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range120
