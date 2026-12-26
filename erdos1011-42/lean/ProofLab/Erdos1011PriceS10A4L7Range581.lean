import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range581Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range581Table : List Erdos1011PriceWitness := [
  ⟨581, 1, 8, 8, 32⟩,
  ⟨581, 4, 8, 8, 32⟩,
  ⟨581, 5, 8, 8, 48⟩,
  ⟨581, 64, 8, 8, 32⟩,
  ⟨581, 68, 8, 8, 48⟩,
  ⟨581, 512, 8, 8, 32⟩,
  ⟨581, 513, 8, 8, 48⟩,
  ⟨581, 516, 8, 8, 48⟩,
  ⟨581, 517, 8, 8, 48⟩,
  ⟨581, 576, 8, 8, 48⟩,
  ⟨581, 580, 8, 8, 48⟩,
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
  ⟨583, 66, 8, 8, 64⟩,
  ⟨583, 68, 8, 8, 64⟩,
  ⟨583, 512, 8, 8, 40⟩,
  ⟨583, 513, 8, 8, 64⟩,
  ⟨583, 514, 8, 8, 64⟩,
  ⟨583, 516, 8, 8, 64⟩,
  ⟨583, 517, 8, 8, 72⟩,
  ⟨583, 576, 8, 8, 64⟩,
  ⟨583, 578, 8, 8, 72⟩,
  ⟨583, 580, 8, 8, 72⟩,
  ⟨584, 8, 8, 8, 24⟩,
  ⟨584, 64, 8, 8, 24⟩,
  ⟨584, 72, 8, 8, 32⟩,
  ⟨584, 512, 8, 8, 24⟩,
  ⟨584, 520, 8, 8, 32⟩,
  ⟨584, 576, 8, 8, 32⟩,
  ⟨584, 584, 0, 8, 24⟩,
  ⟨585, 1, 8, 8, 32⟩,
  ⟨585, 8, 8, 8, 32⟩,
  ⟨585, 9, 8, 8, 48⟩,
  ⟨585, 64, 8, 8, 32⟩,
  ⟨585, 72, 8, 8, 48⟩,
  ⟨585, 512, 8, 8, 32⟩,
  ⟨585, 513, 8, 8, 48⟩,
  ⟨585, 520, 8, 8, 48⟩,
  ⟨585, 521, 8, 8, 48⟩,
  ⟨585, 576, 8, 8, 48⟩,
  ⟨585, 584, 8, 8, 48⟩,
  ⟨586, 2, 8, 8, 32⟩,
  ⟨586, 8, 8, 8, 32⟩,
  ⟨586, 10, 8, 8, 48⟩,
  ⟨586, 64, 8, 8, 32⟩,
  ⟨586, 66, 8, 8, 48⟩,
  ⟨586, 72, 8, 8, 48⟩,
  ⟨586, 74, 8, 8, 48⟩,
  ⟨586, 512, 8, 8, 32⟩,
  ⟨586, 514, 8, 8, 48⟩,
  ⟨586, 520, 8, 8, 48⟩,
  ⟨586, 522, 8, 8, 48⟩,
  ⟨586, 576, 8, 8, 48⟩,
  ⟨586, 578, 8, 8, 48⟩,
  ⟨586, 584, 6, 8, 46⟩,
  ⟨586, 586, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L7Range581Keys : erdos1011PriceS10A4L7Range581Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range581Domain 581 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range581Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range581Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range581 {R J : Nat}
    (hR : 581 ≤ R ∧ R < 587) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range581Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range581Keys erdos1011PriceS10A4L7Range581Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range581
