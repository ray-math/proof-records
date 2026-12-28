import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range55Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 8, 8, 40⟩,
  ⟨55, 2, 8, 8, 40⟩,
  ⟨55, 4, 8, 8, 40⟩,
  ⟨55, 5, 8, 8, 64⟩,
  ⟨55, 16, 8, 8, 40⟩,
  ⟨55, 18, 8, 8, 64⟩,
  ⟨55, 20, 8, 8, 64⟩,
  ⟨55, 32, 8, 8, 40⟩,
  ⟨55, 33, 8, 8, 64⟩,
  ⟨55, 34, 8, 8, 64⟩,
  ⟨55, 36, 8, 8, 64⟩,
  ⟨55, 37, 8, 8, 72⟩,
  ⟨55, 48, 8, 8, 64⟩,
  ⟨55, 50, 8, 8, 72⟩,
  ⟨55, 52, 8, 8, 72⟩,
  ⟨56, 8, 8, 8, 24⟩,
  ⟨56, 16, 8, 8, 24⟩,
  ⟨56, 32, 8, 8, 24⟩,
  ⟨56, 40, 8, 8, 32⟩,
  ⟨56, 48, 8, 8, 32⟩,
  ⟨57, 1, 8, 8, 32⟩,
  ⟨57, 8, 8, 8, 32⟩,
  ⟨57, 9, 8, 8, 48⟩,
  ⟨57, 16, 8, 8, 32⟩,
  ⟨57, 32, 8, 8, 32⟩,
  ⟨57, 33, 8, 8, 48⟩,
  ⟨57, 40, 8, 8, 48⟩,
  ⟨57, 41, 8, 8, 48⟩,
  ⟨57, 48, 8, 8, 48⟩,
  ⟨58, 2, 8, 8, 32⟩,
  ⟨58, 8, 8, 8, 32⟩,
  ⟨58, 10, 8, 8, 48⟩,
  ⟨58, 16, 8, 8, 32⟩,
  ⟨58, 18, 8, 8, 48⟩,
  ⟨58, 32, 8, 8, 32⟩,
  ⟨58, 34, 8, 8, 48⟩,
  ⟨58, 40, 8, 8, 48⟩,
  ⟨58, 42, 8, 8, 48⟩,
  ⟨58, 48, 8, 8, 48⟩,
  ⟨58, 50, 8, 8, 48⟩,
  ⟨59, 1, 8, 8, 40⟩,
  ⟨59, 2, 8, 8, 40⟩,
  ⟨59, 8, 8, 8, 40⟩,
  ⟨59, 9, 8, 8, 64⟩,
  ⟨59, 10, 8, 8, 64⟩,
  ⟨59, 16, 8, 8, 40⟩,
  ⟨59, 18, 8, 8, 64⟩,
  ⟨59, 32, 8, 8, 40⟩,
  ⟨59, 33, 8, 8, 64⟩,
  ⟨59, 34, 8, 8, 64⟩,
  ⟨59, 40, 8, 8, 64⟩,
  ⟨59, 41, 8, 8, 72⟩,
  ⟨59, 42, 8, 8, 72⟩,
  ⟨59, 48, 8, 8, 64⟩,
  ⟨59, 50, 8, 8, 72⟩,
  ⟨60, 4, 8, 8, 32⟩,
  ⟨60, 8, 8, 8, 32⟩,
  ⟨60, 16, 8, 8, 32⟩,
  ⟨60, 20, 8, 8, 48⟩,
  ⟨60, 32, 8, 8, 32⟩,
  ⟨60, 36, 8, 8, 48⟩,
  ⟨60, 40, 8, 8, 48⟩,
  ⟨60, 48, 8, 8, 48⟩,
  ⟨60, 52, 8, 8, 48⟩,
  ⟨61, 1, 8, 8, 40⟩,
  ⟨61, 4, 8, 8, 40⟩,
  ⟨61, 5, 8, 8, 64⟩,
  ⟨61, 8, 8, 8, 40⟩,
  ⟨61, 9, 8, 8, 64⟩,
  ⟨61, 16, 8, 8, 40⟩,
  ⟨61, 20, 8, 8, 64⟩,
  ⟨61, 32, 8, 8, 40⟩,
  ⟨61, 33, 8, 8, 64⟩,
  ⟨61, 36, 8, 8, 64⟩,
  ⟨61, 37, 8, 8, 72⟩,
  ⟨61, 40, 8, 8, 64⟩,
  ⟨61, 41, 8, 8, 72⟩,
  ⟨61, 48, 8, 8, 64⟩,
  ⟨61, 52, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L5Range55Keys : erdos1011PriceS10A4L5Range55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range55Domain 55 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range55Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range55Keys erdos1011PriceS10A4L5Range55Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range55
