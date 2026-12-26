import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range540Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range540Table : List Erdos1011PriceWitness := [
  ⟨540, 4, 8, 6, 32⟩,
  ⟨540, 8, 8, 8, 32⟩,
  ⟨540, 16, 8, 6, 32⟩,
  ⟨540, 20, 8, 8, 48⟩,
  ⟨540, 512, 8, 8, 32⟩,
  ⟨540, 516, 8, 8, 50⟩,
  ⟨540, 520, 6, 10, 48⟩,
  ⟨540, 528, 8, 8, 50⟩,
  ⟨540, 532, 8, 10, 54⟩,
  ⟨541, 1, 8, 4, 38⟩,
  ⟨541, 4, 8, 6, 38⟩,
  ⟨541, 5, 8, 6, 62⟩,
  ⟨541, 8, 6, 8, 40⟩,
  ⟨541, 9, 6, 8, 60⟩,
  ⟨541, 16, 8, 6, 40⟩,
  ⟨541, 17, 6, 6, 62⟩,
  ⟨541, 20, 6, 6, 64⟩,
  ⟨541, 21, 6, 8, 72⟩,
  ⟨541, 512, 6, 8, 40⟩,
  ⟨541, 513, 6, 8, 60⟩,
  ⟨541, 516, 6, 8, 60⟩,
  ⟨541, 517, 6, 8, 70⟩,
  ⟨541, 520, 6, 10, 58⟩,
  ⟨541, 521, 6, 10, 68⟩,
  ⟨541, 528, 6, 8, 60⟩,
  ⟨541, 529, 6, 8, 68⟩,
  ⟨541, 532, 6, 8, 70⟩,
  ⟨541, 533, 6, 10, 70⟩,
  ⟨542, 2, 6, 6, 36⟩,
  ⟨542, 4, 6, 6, 36⟩,
  ⟨542, 8, 6, 6, 36⟩,
  ⟨542, 10, 6, 8, 56⟩,
  ⟨542, 16, 6, 6, 36⟩,
  ⟨542, 18, 6, 6, 56⟩,
  ⟨542, 20, 6, 8, 56⟩,
  ⟨542, 512, 6, 6, 36⟩,
  ⟨542, 514, 6, 8, 56⟩,
  ⟨542, 516, 6, 8, 56⟩,
  ⟨542, 520, 6, 8, 56⟩,
  ⟨542, 522, 6, 10, 68⟩,
  ⟨542, 528, 6, 8, 56⟩,
  ⟨542, 530, 6, 8, 66⟩,
  ⟨542, 532, 6, 10, 68⟩,
  ⟨543, 1, 6, 4, 36⟩,
  ⟨543, 2, 6, 6, 36⟩,
  ⟨543, 4, 6, 6, 36⟩,
  ⟨543, 5, 6, 6, 62⟩,
  ⟨543, 8, 6, 6, 36⟩,
  ⟨543, 9, 6, 6, 62⟩,
  ⟨543, 10, 4, 8, 64⟩,
  ⟨543, 16, 6, 4, 36⟩,
  ⟨543, 17, 6, 6, 60⟩,
  ⟨543, 18, 6, 6, 62⟩,
  ⟨543, 20, 6, 6, 62⟩,
  ⟨543, 21, 4, 8, 78⟩,
  ⟨543, 512, 6, 6, 36⟩,
  ⟨543, 513, 6, 6, 62⟩,
  ⟨543, 514, 4, 8, 64⟩,
  ⟨543, 516, 4, 8, 64⟩,
  ⟨543, 517, 4, 8, 76⟩,
  ⟨543, 520, 4, 8, 64⟩,
  ⟨543, 521, 4, 8, 76⟩,
  ⟨543, 522, 4, 8, 76⟩,
  ⟨543, 528, 6, 6, 62⟩,
  ⟨543, 529, 4, 8, 78⟩,
  ⟨543, 530, 4, 8, 76⟩,
  ⟨543, 532, 4, 8, 76⟩,
  ⟨543, 533, 4, 8, 84⟩,
  ⟨544, 32, 10, 8, 18⟩,
  ⟨544, 512, 8, 10, 18⟩,
  ⟨544, 544, 0, 10, 20⟩,
  ⟨545, 1, 10, 8, 28⟩,
  ⟨545, 32, 10, 8, 28⟩,
  ⟨545, 33, 10, 8, 36⟩,
  ⟨545, 512, 8, 10, 26⟩,
  ⟨545, 513, 6, 10, 36⟩,
  ⟨545, 544, 6, 10, 36⟩,
  ⟨545, 545, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range540Keys : erdos1011PriceS10A5L9Range540Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range540Domain 540 6 := by decide +kernel

theorem erdos1011PriceS10A5L9Range540Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range540Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range540 {R J : Nat}
    (hR : 540 ≤ R ∧ R < 546) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range540Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range540Keys erdos1011PriceS10A5L9Range540Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range540
