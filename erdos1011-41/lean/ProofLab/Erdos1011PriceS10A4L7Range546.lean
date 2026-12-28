import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range546Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range546Table : List Erdos1011PriceWitness := [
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
  ⟨548, 548, 0, 8, 24⟩,
  ⟨549, 1, 8, 8, 32⟩,
  ⟨549, 4, 8, 8, 32⟩,
  ⟨549, 5, 8, 8, 48⟩,
  ⟨549, 32, 8, 8, 32⟩,
  ⟨549, 33, 8, 8, 48⟩,
  ⟨549, 36, 8, 8, 48⟩,
  ⟨549, 37, 8, 8, 48⟩,
  ⟨549, 512, 8, 8, 32⟩,
  ⟨549, 513, 8, 8, 48⟩,
  ⟨549, 516, 8, 8, 48⟩,
  ⟨549, 517, 8, 8, 48⟩,
  ⟨549, 544, 8, 8, 48⟩,
  ⟨549, 545, 8, 8, 48⟩,
  ⟨549, 548, 6, 8, 46⟩,
  ⟨549, 549, 0, 8, 32⟩,
  ⟨550, 2, 8, 8, 32⟩,
  ⟨550, 4, 8, 8, 32⟩,
  ⟨550, 32, 8, 8, 32⟩,
  ⟨550, 34, 8, 8, 48⟩,
  ⟨550, 36, 8, 8, 48⟩,
  ⟨550, 512, 8, 8, 32⟩,
  ⟨550, 514, 8, 8, 48⟩,
  ⟨550, 516, 8, 8, 48⟩,
  ⟨550, 544, 8, 8, 48⟩,
  ⟨550, 546, 8, 8, 48⟩,
  ⟨550, 548, 8, 8, 48⟩,
  ⟨551, 1, 8, 8, 40⟩,
  ⟨551, 2, 8, 8, 40⟩,
  ⟨551, 4, 8, 8, 40⟩,
  ⟨551, 5, 8, 8, 64⟩,
  ⟨551, 32, 8, 6, 40⟩,
  ⟨551, 33, 8, 8, 64⟩,
  ⟨551, 34, 8, 8, 64⟩,
  ⟨551, 36, 8, 8, 64⟩,
  ⟨551, 37, 8, 8, 72⟩,
  ⟨551, 512, 8, 8, 40⟩,
  ⟨551, 513, 8, 8, 64⟩,
  ⟨551, 514, 8, 8, 64⟩,
  ⟨551, 516, 8, 8, 64⟩,
  ⟨551, 517, 8, 8, 72⟩,
  ⟨551, 544, 8, 8, 64⟩,
  ⟨551, 545, 8, 8, 72⟩,
  ⟨551, 546, 6, 8, 72⟩,
  ⟨551, 548, 8, 8, 72⟩,
  ⟨551, 549, 8, 8, 64⟩,
  ⟨552, 8, 8, 8, 24⟩,
  ⟨552, 32, 8, 8, 24⟩,
  ⟨552, 40, 8, 8, 32⟩,
  ⟨552, 512, 8, 8, 24⟩,
  ⟨552, 520, 8, 8, 32⟩,
  ⟨552, 544, 8, 8, 32⟩,
  ⟨552, 552, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range546Keys : erdos1011PriceS10A4L7Range546Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range546Domain 546 7 := by decide +kernel

theorem erdos1011PriceS10A4L7Range546Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range546Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range546 {R J : Nat}
    (hR : 546 ≤ R ∧ R < 553) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range546Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range546Keys erdos1011PriceS10A4L7Range546Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range546
