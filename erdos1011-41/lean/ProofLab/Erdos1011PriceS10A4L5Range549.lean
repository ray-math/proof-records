import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range549Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range549Table : List Erdos1011PriceWitness := [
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
  ⟨549, 548, 8, 8, 48⟩,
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
  ⟨551, 32, 8, 8, 40⟩,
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
  ⟨551, 546, 8, 8, 72⟩,
  ⟨551, 548, 8, 8, 72⟩,
  ⟨551, 549, 8, 8, 64⟩,
  ⟨552, 8, 8, 8, 24⟩,
  ⟨552, 32, 8, 8, 24⟩,
  ⟨552, 40, 8, 8, 32⟩,
  ⟨552, 512, 8, 8, 24⟩,
  ⟨552, 520, 8, 8, 32⟩,
  ⟨552, 544, 8, 8, 32⟩,
  ⟨552, 552, 0, 8, 24⟩,
  ⟨553, 1, 8, 8, 32⟩,
  ⟨553, 8, 8, 8, 32⟩,
  ⟨553, 9, 8, 8, 48⟩,
  ⟨553, 32, 8, 8, 32⟩,
  ⟨553, 33, 8, 8, 48⟩,
  ⟨553, 40, 8, 8, 48⟩,
  ⟨553, 41, 8, 8, 48⟩,
  ⟨553, 512, 8, 8, 32⟩,
  ⟨553, 513, 8, 8, 48⟩,
  ⟨553, 520, 8, 8, 48⟩,
  ⟨553, 521, 8, 8, 48⟩,
  ⟨553, 544, 8, 8, 48⟩,
  ⟨553, 545, 8, 8, 48⟩,
  ⟨553, 552, 8, 8, 48⟩,
  ⟨553, 553, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range549Keys : erdos1011PriceS10A4L5Range549Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range549Domain 549 5 := by decide +kernel

theorem erdos1011PriceS10A4L5Range549Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range549Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range549 {R J : Nat}
    (hR : 549 ≤ R ∧ R < 554) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range549Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range549Keys erdos1011PriceS10A4L5Range549Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range549
