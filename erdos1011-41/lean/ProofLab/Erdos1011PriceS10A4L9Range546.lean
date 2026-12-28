import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range546Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range546Table : List Erdos1011PriceWitness := [
  ⟨546, 2, 8, 8, 24⟩,
  ⟨546, 32, 8, 8, 24⟩,
  ⟨546, 34, 8, 8, 32⟩,
  ⟨546, 512, 8, 8, 24⟩,
  ⟨546, 514, 6, 8, 32⟩,
  ⟨546, 544, 6, 8, 32⟩,
  ⟨546, 546, 0, 8, 24⟩,
  ⟨547, 1, 8, 8, 32⟩,
  ⟨547, 2, 8, 8, 32⟩,
  ⟨547, 32, 8, 6, 30⟩,
  ⟨547, 33, 8, 8, 48⟩,
  ⟨547, 34, 8, 8, 48⟩,
  ⟨547, 512, 8, 8, 32⟩,
  ⟨547, 513, 6, 8, 44⟩,
  ⟨547, 514, 6, 8, 44⟩,
  ⟨547, 544, 6, 8, 48⟩,
  ⟨547, 545, 6, 8, 46⟩,
  ⟨547, 546, 6, 8, 46⟩,
  ⟨548, 4, 8, 8, 24⟩,
  ⟨548, 32, 8, 8, 24⟩,
  ⟨548, 36, 8, 8, 32⟩,
  ⟨548, 512, 8, 8, 24⟩,
  ⟨548, 516, 8, 8, 32⟩,
  ⟨548, 544, 8, 8, 32⟩,
  ⟨548, 548, 0, 8, 24⟩,
  ⟨549, 1, 8, 6, 30⟩,
  ⟨549, 4, 8, 6, 32⟩,
  ⟨549, 5, 8, 8, 48⟩,
  ⟨549, 32, 8, 8, 32⟩,
  ⟨549, 33, 8, 8, 48⟩,
  ⟨549, 36, 8, 8, 48⟩,
  ⟨549, 37, 8, 8, 48⟩,
  ⟨549, 512, 6, 8, 32⟩,
  ⟨549, 513, 6, 8, 46⟩,
  ⟨549, 516, 6, 8, 44⟩,
  ⟨549, 517, 6, 8, 46⟩,
  ⟨549, 544, 6, 8, 42⟩,
  ⟨549, 545, 6, 8, 44⟩,
  ⟨549, 548, 6, 8, 42⟩,
  ⟨549, 549, 0, 8, 32⟩,
  ⟨550, 2, 8, 8, 32⟩,
  ⟨550, 4, 8, 8, 32⟩,
  ⟨550, 32, 8, 6, 32⟩,
  ⟨550, 34, 8, 8, 48⟩,
  ⟨550, 36, 8, 8, 48⟩,
  ⟨550, 512, 8, 8, 32⟩,
  ⟨550, 514, 6, 8, 48⟩,
  ⟨550, 516, 6, 8, 46⟩,
  ⟨550, 544, 8, 8, 48⟩,
  ⟨550, 546, 6, 8, 48⟩,
  ⟨550, 548, 6, 8, 46⟩,
  ⟨551, 1, 8, 6, 38⟩,
  ⟨551, 2, 6, 8, 38⟩,
  ⟨551, 4, 6, 6, 40⟩,
  ⟨551, 5, 6, 8, 60⟩,
  ⟨551, 32, 8, 6, 38⟩,
  ⟨551, 33, 6, 6, 60⟩,
  ⟨551, 34, 6, 8, 58⟩,
  ⟨551, 36, 6, 6, 58⟩,
  ⟨551, 37, 6, 8, 68⟩,
  ⟨551, 512, 6, 8, 38⟩,
  ⟨551, 513, 6, 8, 58⟩,
  ⟨551, 514, 6, 8, 54⟩,
  ⟨551, 516, 6, 8, 56⟩,
  ⟨551, 517, 6, 8, 64⟩,
  ⟨551, 544, 6, 8, 58⟩,
  ⟨551, 545, 6, 8, 66⟩,
  ⟨551, 546, 6, 8, 62⟩,
  ⟨551, 548, 6, 8, 64⟩,
  ⟨551, 549, 6, 8, 60⟩,
  ⟨552, 8, 8, 6, 24⟩,
  ⟨552, 32, 8, 6, 24⟩,
  ⟨552, 40, 8, 8, 32⟩,
  ⟨552, 512, 6, 8, 24⟩,
  ⟨552, 520, 6, 8, 30⟩,
  ⟨552, 544, 6, 8, 30⟩,
  ⟨552, 552, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L9Range546Keys : erdos1011PriceS10A4L9Range546Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range546Domain 546 7 := by decide +kernel

theorem erdos1011PriceS10A4L9Range546Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range546Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range546 {R J : Nat}
    (hR : 546 ≤ R ∧ R < 553) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range546Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range546Keys erdos1011PriceS10A4L9Range546Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range546
