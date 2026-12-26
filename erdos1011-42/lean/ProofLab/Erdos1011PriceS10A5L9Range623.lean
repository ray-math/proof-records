import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range623Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range623Table : List Erdos1011PriceWitness := [
  ⟨623, 1, 6, 4, 42⟩,
  ⟨623, 2, 4, 6, 42⟩,
  ⟨623, 4, 4, 6, 42⟩,
  ⟨623, 5, 4, 6, 64⟩,
  ⟨623, 8, 6, 4, 40⟩,
  ⟨623, 9, 4, 4, 66⟩,
  ⟨623, 10, 4, 6, 64⟩,
  ⟨623, 32, 6, 4, 40⟩,
  ⟨623, 33, 4, 4, 66⟩,
  ⟨623, 34, 4, 6, 64⟩,
  ⟨623, 36, 4, 6, 64⟩,
  ⟨623, 37, 4, 6, 80⟩,
  ⟨623, 40, 4, 4, 68⟩,
  ⟨623, 41, 4, 6, 82⟩,
  ⟨623, 42, 4, 6, 82⟩,
  ⟨623, 64, 6, 4, 42⟩,
  ⟨623, 65, 4, 6, 64⟩,
  ⟨623, 66, 4, 6, 64⟩,
  ⟨623, 68, 4, 6, 64⟩,
  ⟨623, 69, 4, 6, 80⟩,
  ⟨623, 72, 4, 4, 66⟩,
  ⟨623, 73, 4, 6, 78⟩,
  ⟨623, 74, 4, 6, 80⟩,
  ⟨623, 512, 4, 6, 42⟩,
  ⟨623, 513, 4, 6, 64⟩,
  ⟨623, 514, 4, 6, 64⟩,
  ⟨623, 516, 4, 6, 64⟩,
  ⟨623, 517, 4, 8, 80⟩,
  ⟨623, 520, 4, 6, 64⟩,
  ⟨623, 521, 4, 6, 80⟩,
  ⟨623, 522, 4, 8, 80⟩,
  ⟨623, 544, 4, 6, 64⟩,
  ⟨623, 545, 4, 6, 80⟩,
  ⟨623, 546, 4, 8, 80⟩,
  ⟨623, 548, 4, 8, 80⟩,
  ⟨623, 549, 3, 8, 90⟩,
  ⟨623, 552, 4, 6, 82⟩,
  ⟨623, 553, 4, 8, 92⟩,
  ⟨623, 554, 4, 8, 92⟩,
  ⟨623, 576, 4, 6, 64⟩,
  ⟨623, 577, 4, 6, 80⟩,
  ⟨623, 578, 4, 8, 80⟩,
  ⟨623, 580, 3, 8, 80⟩,
  ⟨623, 581, 3, 8, 87⟩,
  ⟨623, 584, 4, 6, 80⟩,
  ⟨623, 585, 3, 8, 88⟩,
  ⟨623, 586, 3, 8, 90⟩,
  ⟨624, 16, 8, 6, 32⟩,
  ⟨624, 32, 8, 8, 32⟩,
  ⟨624, 64, 8, 6, 32⟩,
  ⟨624, 80, 8, 8, 48⟩,
  ⟨624, 512, 8, 8, 32⟩,
  ⟨624, 528, 8, 8, 50⟩,
  ⟨624, 544, 6, 10, 48⟩,
  ⟨624, 576, 8, 8, 50⟩,
  ⟨624, 592, 8, 10, 54⟩,
  ⟨625, 1, 8, 6, 38⟩,
  ⟨625, 16, 8, 6, 38⟩,
  ⟨625, 17, 6, 6, 60⟩,
  ⟨625, 32, 6, 8, 38⟩,
  ⟨625, 33, 6, 8, 58⟩,
  ⟨625, 64, 6, 6, 40⟩,
  ⟨625, 65, 6, 6, 58⟩,
  ⟨625, 80, 6, 8, 60⟩,
  ⟨625, 81, 6, 8, 68⟩,
  ⟨625, 512, 6, 8, 38⟩,
  ⟨625, 513, 6, 8, 58⟩,
  ⟨625, 528, 6, 8, 58⟩,
  ⟨625, 529, 6, 8, 68⟩,
  ⟨625, 544, 6, 8, 58⟩,
  ⟨625, 545, 6, 10, 68⟩,
  ⟨625, 576, 6, 8, 58⟩,
  ⟨625, 577, 6, 8, 66⟩,
  ⟨625, 592, 6, 8, 70⟩,
  ⟨625, 593, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range623Keys : erdos1011PriceS10A5L9Range623Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range623Domain 623 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range623Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range623Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range623 {R J : Nat}
    (hR : 623 ≤ R ∧ R < 626) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range623Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range623Keys erdos1011PriceS10A5L9Range623Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range623
