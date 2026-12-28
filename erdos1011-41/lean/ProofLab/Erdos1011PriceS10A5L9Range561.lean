import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range561Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range561Table : List Erdos1011PriceWitness := [
  ⟨561, 1, 8, 6, 32⟩,
  ⟨561, 16, 8, 8, 34⟩,
  ⟨561, 17, 8, 8, 50⟩,
  ⟨561, 32, 8, 8, 34⟩,
  ⟨561, 33, 8, 8, 50⟩,
  ⟨561, 512, 8, 8, 34⟩,
  ⟨561, 513, 6, 8, 50⟩,
  ⟨561, 528, 6, 10, 48⟩,
  ⟨561, 529, 6, 10, 52⟩,
  ⟨561, 544, 6, 10, 48⟩,
  ⟨561, 545, 6, 10, 52⟩,
  ⟨562, 2, 8, 6, 32⟩,
  ⟨562, 16, 8, 8, 32⟩,
  ⟨562, 18, 8, 8, 48⟩,
  ⟨562, 32, 8, 8, 32⟩,
  ⟨562, 34, 8, 8, 48⟩,
  ⟨562, 512, 8, 8, 32⟩,
  ⟨562, 514, 8, 8, 50⟩,
  ⟨562, 528, 6, 10, 50⟩,
  ⟨562, 530, 6, 10, 52⟩,
  ⟨562, 544, 6, 8, 52⟩,
  ⟨562, 546, 6, 10, 54⟩,
  ⟨563, 1, 6, 6, 38⟩,
  ⟨563, 2, 6, 6, 38⟩,
  ⟨563, 16, 6, 6, 38⟩,
  ⟨563, 17, 6, 8, 58⟩,
  ⟨563, 18, 6, 8, 56⟩,
  ⟨563, 32, 6, 6, 38⟩,
  ⟨563, 33, 6, 6, 60⟩,
  ⟨563, 34, 6, 8, 58⟩,
  ⟨563, 512, 6, 8, 36⟩,
  ⟨563, 513, 6, 8, 56⟩,
  ⟨563, 514, 6, 8, 56⟩,
  ⟨563, 528, 6, 8, 56⟩,
  ⟨563, 529, 6, 8, 68⟩,
  ⟨563, 530, 6, 8, 66⟩,
  ⟨563, 544, 6, 8, 56⟩,
  ⟨563, 545, 6, 8, 68⟩,
  ⟨563, 546, 6, 8, 68⟩,
  ⟨564, 4, 8, 6, 32⟩,
  ⟨564, 16, 8, 6, 34⟩,
  ⟨564, 20, 8, 8, 50⟩,
  ⟨564, 32, 8, 8, 34⟩,
  ⟨564, 36, 8, 8, 50⟩,
  ⟨564, 512, 8, 8, 34⟩,
  ⟨564, 516, 6, 8, 50⟩,
  ⟨564, 528, 6, 8, 50⟩,
  ⟨564, 532, 6, 10, 54⟩,
  ⟨564, 544, 6, 10, 46⟩,
  ⟨564, 548, 6, 10, 50⟩,
  ⟨565, 1, 8, 6, 40⟩,
  ⟨565, 4, 8, 4, 40⟩,
  ⟨565, 5, 8, 6, 62⟩,
  ⟨565, 16, 8, 6, 42⟩,
  ⟨565, 17, 8, 6, 64⟩,
  ⟨565, 20, 8, 6, 66⟩,
  ⟨565, 21, 8, 8, 74⟩,
  ⟨565, 32, 8, 8, 42⟩,
  ⟨565, 33, 8, 8, 66⟩,
  ⟨565, 36, 8, 6, 66⟩,
  ⟨565, 37, 8, 8, 74⟩,
  ⟨565, 512, 6, 8, 40⟩,
  ⟨565, 513, 6, 8, 60⟩,
  ⟨565, 516, 6, 8, 60⟩,
  ⟨565, 517, 6, 8, 68⟩,
  ⟨565, 528, 6, 8, 60⟩,
  ⟨565, 529, 6, 8, 68⟩,
  ⟨565, 532, 6, 8, 70⟩,
  ⟨565, 533, 6, 10, 68⟩,
  ⟨565, 544, 6, 10, 58⟩,
  ⟨565, 545, 4, 10, 68⟩,
  ⟨565, 548, 6, 8, 68⟩,
  ⟨565, 549, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range561Keys : erdos1011PriceS10A5L9Range561Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range561Domain 561 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range561Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range561Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range561 {R J : Nat}
    (hR : 561 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range561Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range561Keys erdos1011PriceS10A5L9Range561Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range561
