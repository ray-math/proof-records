import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range581Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range581Table : List Erdos1011PriceWitness := [
  ⟨581, 1, 8, 6, 36⟩,
  ⟨581, 4, 8, 6, 34⟩,
  ⟨581, 5, 8, 8, 52⟩,
  ⟨581, 64, 8, 8, 36⟩,
  ⟨581, 65, 8, 8, 52⟩,
  ⟨581, 68, 8, 8, 52⟩,
  ⟨581, 69, 8, 8, 52⟩,
  ⟨581, 512, 6, 10, 34⟩,
  ⟨581, 513, 6, 10, 48⟩,
  ⟨581, 516, 6, 8, 50⟩,
  ⟨581, 517, 6, 10, 52⟩,
  ⟨581, 576, 6, 10, 46⟩,
  ⟨581, 577, 6, 10, 48⟩,
  ⟨581, 580, 6, 10, 50⟩,
  ⟨581, 581, 0, 10, 40⟩,
  ⟨582, 2, 8, 8, 34⟩,
  ⟨582, 4, 8, 8, 34⟩,
  ⟨582, 64, 8, 6, 32⟩,
  ⟨582, 66, 8, 8, 50⟩,
  ⟨582, 68, 8, 8, 50⟩,
  ⟨582, 512, 8, 8, 34⟩,
  ⟨582, 514, 6, 10, 48⟩,
  ⟨582, 516, 6, 10, 48⟩,
  ⟨582, 576, 6, 8, 50⟩,
  ⟨582, 578, 6, 10, 52⟩,
  ⟨582, 580, 6, 10, 52⟩,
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
  ⟨583, 513, 6, 8, 58⟩,
  ⟨583, 514, 6, 8, 58⟩,
  ⟨583, 516, 6, 8, 58⟩,
  ⟨583, 517, 6, 8, 70⟩,
  ⟨583, 576, 6, 8, 58⟩,
  ⟨583, 577, 6, 8, 66⟩,
  ⟨583, 578, 6, 10, 68⟩,
  ⟨583, 580, 6, 8, 68⟩,
  ⟨583, 581, 6, 10, 68⟩,
  ⟨584, 8, 8, 8, 28⟩,
  ⟨584, 64, 8, 8, 28⟩,
  ⟨584, 72, 8, 8, 36⟩,
  ⟨584, 512, 8, 10, 26⟩,
  ⟨584, 520, 8, 10, 36⟩,
  ⟨584, 576, 8, 10, 36⟩,
  ⟨584, 584, 0, 10, 30⟩,
  ⟨585, 1, 8, 8, 32⟩,
  ⟨585, 8, 8, 8, 32⟩,
  ⟨585, 9, 8, 8, 48⟩,
  ⟨585, 64, 8, 8, 32⟩,
  ⟨585, 65, 8, 8, 48⟩,
  ⟨585, 72, 8, 8, 48⟩,
  ⟨585, 73, 8, 8, 48⟩,
  ⟨585, 512, 8, 8, 32⟩,
  ⟨585, 513, 6, 8, 52⟩,
  ⟨585, 520, 6, 8, 52⟩,
  ⟨585, 521, 6, 10, 52⟩,
  ⟨585, 576, 6, 8, 52⟩,
  ⟨585, 577, 6, 10, 52⟩,
  ⟨585, 584, 6, 10, 52⟩,
  ⟨585, 585, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range581Keys : erdos1011PriceS10A5L9Range581Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range581Domain 581 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range581Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range581Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range581 {R J : Nat}
    (hR : 581 ≤ R ∧ R < 586) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range581Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range581Keys erdos1011PriceS10A5L9Range581Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range581
