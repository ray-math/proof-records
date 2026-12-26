import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range649Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range649Table : List Erdos1011PriceWitness := [
  ⟨649, 1, 8, 6, 36⟩,
  ⟨649, 8, 8, 8, 36⟩,
  ⟨649, 9, 8, 8, 52⟩,
  ⟨649, 128, 8, 6, 34⟩,
  ⟨649, 129, 8, 8, 52⟩,
  ⟨649, 136, 8, 8, 52⟩,
  ⟨649, 137, 8, 8, 52⟩,
  ⟨649, 512, 6, 10, 34⟩,
  ⟨649, 513, 6, 10, 48⟩,
  ⟨649, 520, 6, 10, 46⟩,
  ⟨649, 521, 6, 10, 48⟩,
  ⟨649, 640, 6, 8, 50⟩,
  ⟨649, 641, 6, 10, 52⟩,
  ⟨649, 648, 6, 10, 50⟩,
  ⟨649, 649, 0, 10, 40⟩,
  ⟨650, 2, 8, 6, 36⟩,
  ⟨650, 8, 8, 6, 34⟩,
  ⟨650, 10, 8, 8, 52⟩,
  ⟨650, 128, 8, 8, 36⟩,
  ⟨650, 130, 8, 8, 52⟩,
  ⟨650, 136, 8, 8, 52⟩,
  ⟨650, 138, 8, 8, 52⟩,
  ⟨650, 512, 6, 10, 34⟩,
  ⟨650, 514, 6, 10, 48⟩,
  ⟨650, 520, 6, 8, 50⟩,
  ⟨650, 522, 6, 10, 52⟩,
  ⟨650, 640, 6, 10, 46⟩,
  ⟨650, 642, 6, 10, 48⟩,
  ⟨650, 648, 6, 10, 50⟩,
  ⟨650, 650, 0, 10, 40⟩,
  ⟨651, 1, 8, 6, 42⟩,
  ⟨651, 2, 8, 6, 42⟩,
  ⟨651, 8, 8, 6, 40⟩,
  ⟨651, 9, 8, 6, 64⟩,
  ⟨651, 10, 8, 8, 66⟩,
  ⟨651, 128, 8, 6, 40⟩,
  ⟨651, 129, 8, 8, 66⟩,
  ⟨651, 130, 8, 6, 64⟩,
  ⟨651, 136, 8, 6, 62⟩,
  ⟨651, 137, 8, 8, 74⟩,
  ⟨651, 138, 8, 8, 74⟩,
  ⟨651, 512, 6, 8, 38⟩,
  ⟨651, 513, 6, 8, 58⟩,
  ⟨651, 514, 6, 8, 58⟩,
  ⟨651, 520, 6, 8, 58⟩,
  ⟨651, 521, 6, 8, 66⟩,
  ⟨651, 522, 6, 10, 68⟩,
  ⟨651, 640, 6, 8, 58⟩,
  ⟨651, 641, 6, 10, 68⟩,
  ⟨651, 642, 6, 8, 66⟩,
  ⟨651, 648, 6, 8, 66⟩,
  ⟨651, 649, 6, 10, 66⟩,
  ⟨651, 650, 6, 10, 66⟩,
  ⟨652, 4, 8, 8, 34⟩,
  ⟨652, 8, 8, 8, 34⟩,
  ⟨652, 128, 8, 6, 32⟩,
  ⟨652, 132, 8, 8, 50⟩,
  ⟨652, 136, 8, 8, 50⟩,
  ⟨652, 512, 8, 8, 34⟩,
  ⟨652, 516, 6, 10, 48⟩,
  ⟨652, 520, 6, 10, 48⟩,
  ⟨652, 640, 6, 8, 50⟩,
  ⟨652, 644, 6, 10, 52⟩,
  ⟨652, 648, 6, 10, 52⟩]

theorem erdos1011PriceS10A5L9Range649Keys : erdos1011PriceS10A5L9Range649Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range649Domain 649 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range649Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range649Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range649 {R J : Nat}
    (hR : 649 ≤ R ∧ R < 653) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range649Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range649Keys erdos1011PriceS10A5L9Range649Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range649
