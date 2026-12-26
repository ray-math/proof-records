import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range581Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range581Table : List Erdos1011PriceWitness := [
  ⟨581, 1, 8, 6, 32⟩,
  ⟨581, 4, 8, 6, 30⟩,
  ⟨581, 5, 8, 8, 48⟩,
  ⟨581, 64, 8, 8, 32⟩,
  ⟨581, 65, 8, 8, 48⟩,
  ⟨581, 68, 8, 8, 48⟩,
  ⟨581, 69, 8, 8, 48⟩,
  ⟨581, 512, 6, 8, 32⟩,
  ⟨581, 513, 6, 8, 44⟩,
  ⟨581, 516, 6, 8, 46⟩,
  ⟨581, 517, 6, 8, 46⟩,
  ⟨581, 576, 6, 8, 42⟩,
  ⟨581, 577, 6, 8, 42⟩,
  ⟨581, 580, 6, 8, 44⟩,
  ⟨581, 581, 0, 8, 32⟩,
  ⟨582, 2, 8, 8, 32⟩,
  ⟨582, 4, 8, 8, 32⟩,
  ⟨582, 64, 8, 6, 30⟩,
  ⟨582, 66, 8, 8, 48⟩,
  ⟨582, 68, 8, 8, 48⟩,
  ⟨582, 512, 8, 8, 32⟩,
  ⟨582, 514, 6, 8, 44⟩,
  ⟨582, 516, 6, 8, 44⟩,
  ⟨582, 576, 6, 8, 48⟩,
  ⟨582, 578, 6, 8, 46⟩,
  ⟨582, 580, 6, 8, 46⟩,
  ⟨583, 1, 6, 6, 40⟩,
  ⟨583, 2, 6, 8, 38⟩,
  ⟨583, 4, 8, 6, 38⟩,
  ⟨583, 5, 6, 8, 60⟩,
  ⟨583, 64, 8, 6, 38⟩,
  ⟨583, 65, 6, 6, 58⟩,
  ⟨583, 66, 6, 8, 58⟩,
  ⟨583, 68, 6, 6, 60⟩,
  ⟨583, 69, 6, 8, 68⟩,
  ⟨583, 512, 6, 8, 38⟩,
  ⟨583, 513, 6, 8, 56⟩,
  ⟨583, 514, 6, 8, 54⟩,
  ⟨583, 516, 6, 8, 58⟩,
  ⟨583, 517, 6, 8, 64⟩,
  ⟨583, 576, 6, 8, 58⟩,
  ⟨583, 577, 6, 8, 64⟩,
  ⟨583, 578, 6, 8, 62⟩,
  ⟨583, 580, 6, 8, 66⟩,
  ⟨583, 581, 6, 8, 60⟩,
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
  ⟨585, 65, 8, 8, 48⟩,
  ⟨585, 72, 8, 8, 48⟩,
  ⟨585, 73, 8, 8, 48⟩,
  ⟨585, 512, 8, 8, 32⟩,
  ⟨585, 513, 6, 8, 48⟩,
  ⟨585, 520, 6, 8, 48⟩,
  ⟨585, 521, 6, 8, 46⟩,
  ⟨585, 576, 6, 8, 48⟩,
  ⟨585, 577, 6, 8, 46⟩,
  ⟨585, 584, 6, 8, 46⟩,
  ⟨585, 585, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L9Range581Keys : erdos1011PriceS10A4L9Range581Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range581Domain 581 5 := by decide +kernel

theorem erdos1011PriceS10A4L9Range581Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range581Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range581 {R J : Nat}
    (hR : 581 ≤ R ∧ R < 586) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range581Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range581Keys erdos1011PriceS10A4L9Range581Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range581
