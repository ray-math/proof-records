import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range803Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range803Table : List Erdos1011PriceWitness := [
  ⟨803, 1, 6, 8, 38⟩,
  ⟨803, 2, 8, 6, 38⟩,
  ⟨803, 32, 8, 6, 38⟩,
  ⟨803, 33, 6, 8, 58⟩,
  ⟨803, 34, 6, 6, 60⟩,
  ⟨803, 256, 6, 6, 40⟩,
  ⟨803, 258, 6, 8, 60⟩,
  ⟨803, 288, 6, 6, 58⟩,
  ⟨803, 290, 6, 8, 68⟩,
  ⟨803, 512, 6, 8, 38⟩,
  ⟨803, 513, 6, 8, 58⟩,
  ⟨803, 514, 6, 8, 58⟩,
  ⟨803, 544, 6, 8, 58⟩,
  ⟨803, 545, 6, 10, 68⟩,
  ⟨803, 546, 6, 8, 68⟩,
  ⟨803, 768, 6, 8, 58⟩,
  ⟨803, 770, 6, 8, 70⟩,
  ⟨803, 800, 6, 8, 66⟩,
  ⟨803, 802, 6, 10, 68⟩,
  ⟨804, 4, 8, 8, 32⟩,
  ⟨804, 32, 8, 8, 32⟩,
  ⟨804, 36, 8, 8, 48⟩,
  ⟨804, 256, 8, 8, 32⟩,
  ⟨804, 260, 8, 8, 48⟩,
  ⟨804, 288, 8, 8, 48⟩,
  ⟨804, 292, 8, 8, 48⟩,
  ⟨804, 512, 8, 8, 32⟩,
  ⟨804, 516, 6, 8, 52⟩,
  ⟨804, 544, 6, 8, 52⟩,
  ⟨804, 548, 6, 10, 52⟩,
  ⟨804, 768, 6, 8, 52⟩,
  ⟨804, 772, 6, 10, 52⟩,
  ⟨804, 800, 6, 10, 52⟩,
  ⟨804, 804, 0, 10, 40⟩,
  ⟨805, 1, 8, 6, 38⟩,
  ⟨805, 4, 8, 6, 38⟩,
  ⟨805, 5, 8, 6, 64⟩,
  ⟨805, 32, 8, 6, 40⟩,
  ⟨805, 33, 6, 6, 64⟩,
  ⟨805, 36, 6, 6, 62⟩,
  ⟨805, 37, 6, 8, 72⟩,
  ⟨805, 256, 8, 8, 40⟩,
  ⟨805, 260, 6, 8, 62⟩,
  ⟨805, 288, 6, 8, 60⟩,
  ⟨805, 292, 6, 8, 68⟩,
  ⟨805, 512, 6, 8, 38⟩,
  ⟨805, 513, 6, 8, 58⟩,
  ⟨805, 516, 6, 8, 58⟩,
  ⟨805, 517, 6, 8, 70⟩,
  ⟨805, 544, 6, 8, 58⟩,
  ⟨805, 545, 6, 8, 68⟩,
  ⟨805, 548, 6, 8, 66⟩,
  ⟨805, 549, 6, 10, 68⟩,
  ⟨805, 768, 6, 8, 58⟩,
  ⟨805, 772, 6, 8, 68⟩,
  ⟨805, 800, 4, 10, 66⟩,
  ⟨805, 804, 4, 10, 64⟩,
  ⟨806, 2, 8, 6, 38⟩,
  ⟨806, 4, 8, 8, 40⟩,
  ⟨806, 32, 8, 6, 40⟩,
  ⟨806, 34, 6, 6, 64⟩,
  ⟨806, 36, 6, 8, 60⟩,
  ⟨806, 256, 8, 6, 38⟩,
  ⟨806, 258, 8, 6, 64⟩,
  ⟨806, 260, 6, 8, 62⟩,
  ⟨806, 288, 6, 6, 62⟩,
  ⟨806, 290, 6, 8, 72⟩,
  ⟨806, 292, 6, 8, 68⟩,
  ⟨806, 512, 6, 8, 38⟩,
  ⟨806, 514, 6, 8, 58⟩,
  ⟨806, 516, 6, 8, 58⟩,
  ⟨806, 544, 6, 8, 58⟩,
  ⟨806, 546, 6, 8, 68⟩,
  ⟨806, 548, 4, 10, 66⟩,
  ⟨806, 768, 6, 8, 58⟩,
  ⟨806, 770, 6, 8, 70⟩,
  ⟨806, 772, 6, 8, 68⟩,
  ⟨806, 800, 6, 8, 66⟩,
  ⟨806, 802, 6, 10, 68⟩,
  ⟨806, 804, 4, 10, 64⟩]

theorem erdos1011PriceS10A5L9Range803Keys : erdos1011PriceS10A5L9Range803Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range803Domain 803 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range803Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range803Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range803 {R J : Nat}
    (hR : 803 ≤ R ∧ R < 807) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range803Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range803Keys erdos1011PriceS10A5L9Range803Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range803
