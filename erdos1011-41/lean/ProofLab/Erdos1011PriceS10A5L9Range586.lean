import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range586Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range586Table : List Erdos1011PriceWitness := [
  ⟨586, 2, 8, 6, 34⟩,
  ⟨586, 8, 8, 6, 36⟩,
  ⟨586, 10, 8, 8, 52⟩,
  ⟨586, 64, 8, 8, 36⟩,
  ⟨586, 66, 8, 8, 52⟩,
  ⟨586, 72, 8, 8, 52⟩,
  ⟨586, 74, 8, 8, 52⟩,
  ⟨586, 512, 6, 10, 34⟩,
  ⟨586, 514, 6, 8, 50⟩,
  ⟨586, 520, 6, 10, 48⟩,
  ⟨586, 522, 6, 10, 52⟩,
  ⟨586, 576, 6, 10, 46⟩,
  ⟨586, 578, 6, 10, 50⟩,
  ⟨586, 584, 6, 10, 48⟩,
  ⟨586, 586, 0, 10, 40⟩,
  ⟨587, 1, 8, 8, 40⟩,
  ⟨587, 2, 8, 6, 38⟩,
  ⟨587, 8, 8, 6, 38⟩,
  ⟨587, 9, 6, 8, 62⟩,
  ⟨587, 10, 8, 6, 64⟩,
  ⟨587, 64, 8, 6, 40⟩,
  ⟨587, 65, 6, 8, 60⟩,
  ⟨587, 66, 6, 6, 64⟩,
  ⟨587, 72, 6, 6, 62⟩,
  ⟨587, 73, 6, 8, 68⟩,
  ⟨587, 74, 6, 8, 72⟩,
  ⟨587, 512, 6, 8, 38⟩,
  ⟨587, 513, 6, 8, 58⟩,
  ⟨587, 514, 6, 8, 58⟩,
  ⟨587, 520, 6, 8, 58⟩,
  ⟨587, 521, 6, 8, 68⟩,
  ⟨587, 522, 6, 8, 70⟩,
  ⟨587, 576, 6, 8, 58⟩,
  ⟨587, 577, 4, 10, 66⟩,
  ⟨587, 578, 6, 8, 68⟩,
  ⟨587, 584, 6, 8, 66⟩,
  ⟨587, 585, 4, 10, 64⟩,
  ⟨587, 586, 6, 10, 68⟩,
  ⟨588, 4, 8, 8, 32⟩,
  ⟨588, 8, 8, 8, 32⟩,
  ⟨588, 64, 8, 6, 32⟩,
  ⟨588, 68, 8, 8, 48⟩,
  ⟨588, 72, 8, 8, 48⟩,
  ⟨588, 512, 8, 8, 32⟩,
  ⟨588, 516, 6, 8, 52⟩,
  ⟨588, 520, 6, 10, 50⟩,
  ⟨588, 576, 8, 8, 50⟩,
  ⟨588, 580, 6, 10, 54⟩,
  ⟨588, 584, 6, 10, 52⟩,
  ⟨589, 1, 8, 6, 38⟩,
  ⟨589, 4, 8, 6, 38⟩,
  ⟨589, 5, 8, 6, 64⟩,
  ⟨589, 8, 8, 8, 40⟩,
  ⟨589, 9, 6, 8, 62⟩,
  ⟨589, 64, 8, 6, 40⟩,
  ⟨589, 65, 6, 6, 62⟩,
  ⟨589, 68, 6, 6, 64⟩,
  ⟨589, 69, 6, 8, 72⟩,
  ⟨589, 72, 6, 8, 60⟩,
  ⟨589, 73, 6, 8, 68⟩,
  ⟨589, 512, 6, 8, 38⟩,
  ⟨589, 513, 6, 8, 58⟩,
  ⟨589, 516, 6, 8, 58⟩,
  ⟨589, 517, 6, 8, 70⟩,
  ⟨589, 520, 6, 8, 58⟩,
  ⟨589, 521, 6, 8, 68⟩,
  ⟨589, 576, 6, 8, 58⟩,
  ⟨589, 577, 6, 8, 66⟩,
  ⟨589, 580, 6, 8, 68⟩,
  ⟨589, 581, 6, 10, 68⟩,
  ⟨589, 584, 4, 10, 66⟩,
  ⟨589, 585, 4, 10, 64⟩]

theorem erdos1011PriceS10A5L9Range586Keys : erdos1011PriceS10A5L9Range586Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range586Domain 586 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range586Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range586Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range586 {R J : Nat}
    (hR : 586 ≤ R ∧ R < 590) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range586Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range586Keys erdos1011PriceS10A5L9Range586Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range586
