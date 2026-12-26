import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range577Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range577Table : List Erdos1011PriceWitness := [
  ⟨577, 1, 8, 8, 24⟩,
  ⟨577, 64, 8, 8, 24⟩,
  ⟨577, 65, 8, 8, 32⟩,
  ⟨577, 512, 8, 8, 24⟩,
  ⟨577, 513, 8, 8, 32⟩,
  ⟨577, 576, 8, 8, 32⟩,
  ⟨577, 577, 0, 8, 24⟩,
  ⟨578, 2, 8, 8, 24⟩,
  ⟨578, 64, 8, 8, 24⟩,
  ⟨578, 66, 8, 8, 32⟩,
  ⟨578, 512, 8, 8, 24⟩,
  ⟨578, 514, 8, 8, 32⟩,
  ⟨578, 576, 8, 8, 32⟩,
  ⟨578, 578, 0, 8, 24⟩,
  ⟨579, 1, 8, 8, 32⟩,
  ⟨579, 2, 8, 8, 32⟩,
  ⟨579, 64, 8, 8, 32⟩,
  ⟨579, 65, 8, 8, 48⟩,
  ⟨579, 66, 8, 8, 48⟩,
  ⟨579, 512, 8, 8, 32⟩,
  ⟨579, 513, 8, 8, 48⟩,
  ⟨579, 514, 8, 8, 48⟩,
  ⟨579, 576, 8, 8, 48⟩,
  ⟨579, 577, 8, 8, 48⟩,
  ⟨579, 578, 8, 8, 48⟩,
  ⟨580, 4, 8, 8, 24⟩,
  ⟨580, 64, 8, 8, 24⟩,
  ⟨580, 68, 8, 8, 32⟩,
  ⟨580, 512, 8, 8, 24⟩,
  ⟨580, 516, 8, 8, 32⟩,
  ⟨580, 576, 8, 8, 32⟩,
  ⟨580, 580, 0, 8, 24⟩,
  ⟨581, 1, 8, 8, 32⟩,
  ⟨581, 4, 8, 8, 32⟩,
  ⟨581, 5, 8, 8, 48⟩,
  ⟨581, 64, 8, 8, 32⟩,
  ⟨581, 65, 8, 8, 48⟩,
  ⟨581, 68, 8, 8, 48⟩,
  ⟨581, 69, 8, 8, 48⟩,
  ⟨581, 512, 8, 8, 32⟩,
  ⟨581, 513, 8, 8, 48⟩,
  ⟨581, 516, 8, 8, 48⟩,
  ⟨581, 517, 8, 8, 48⟩,
  ⟨581, 576, 8, 8, 48⟩,
  ⟨581, 577, 8, 8, 48⟩,
  ⟨581, 580, 8, 8, 48⟩,
  ⟨581, 581, 0, 8, 32⟩,
  ⟨582, 2, 8, 8, 32⟩,
  ⟨582, 4, 8, 8, 32⟩,
  ⟨582, 64, 8, 8, 32⟩,
  ⟨582, 66, 8, 8, 48⟩,
  ⟨582, 68, 8, 8, 48⟩,
  ⟨582, 512, 8, 8, 32⟩,
  ⟨582, 514, 8, 8, 48⟩,
  ⟨582, 516, 8, 8, 48⟩,
  ⟨582, 576, 8, 8, 48⟩,
  ⟨582, 578, 8, 8, 48⟩,
  ⟨582, 580, 8, 8, 48⟩,
  ⟨583, 1, 8, 8, 40⟩,
  ⟨583, 2, 8, 8, 40⟩,
  ⟨583, 4, 8, 8, 40⟩,
  ⟨583, 5, 8, 8, 64⟩,
  ⟨583, 64, 8, 8, 40⟩,
  ⟨583, 65, 8, 8, 64⟩,
  ⟨583, 66, 8, 8, 64⟩,
  ⟨583, 68, 8, 8, 64⟩,
  ⟨583, 69, 8, 8, 72⟩,
  ⟨583, 512, 8, 8, 40⟩,
  ⟨583, 513, 8, 8, 64⟩,
  ⟨583, 514, 8, 8, 64⟩,
  ⟨583, 516, 8, 8, 64⟩,
  ⟨583, 517, 8, 8, 72⟩,
  ⟨583, 576, 8, 8, 64⟩,
  ⟨583, 577, 8, 8, 72⟩,
  ⟨583, 578, 8, 8, 72⟩,
  ⟨583, 580, 8, 8, 72⟩,
  ⟨583, 581, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range577Keys : erdos1011PriceS10A4L5Range577Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range577Domain 577 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range577Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range577Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range577 {R J : Nat}
    (hR : 577 ≤ R ∧ R < 584) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range577Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range577Keys erdos1011PriceS10A4L5Range577Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range577
