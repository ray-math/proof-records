import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range768Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range768Table : List Erdos1011PriceWitness := [
  ⟨768, 256, 10, 8, 18⟩,
  ⟨768, 512, 8, 10, 18⟩,
  ⟨768, 768, 0, 10, 20⟩,
  ⟨769, 1, 8, 8, 26⟩,
  ⟨769, 256, 8, 8, 26⟩,
  ⟨769, 512, 8, 8, 26⟩,
  ⟨769, 513, 8, 10, 36⟩,
  ⟨769, 768, 8, 10, 36⟩,
  ⟨770, 2, 10, 6, 28⟩,
  ⟨770, 256, 10, 6, 28⟩,
  ⟨770, 258, 10, 8, 36⟩,
  ⟨770, 512, 6, 10, 26⟩,
  ⟨770, 514, 6, 10, 34⟩,
  ⟨770, 768, 6, 10, 34⟩,
  ⟨770, 770, 0, 10, 30⟩,
  ⟨771, 1, 8, 8, 32⟩,
  ⟨771, 2, 8, 6, 32⟩,
  ⟨771, 256, 8, 6, 32⟩,
  ⟨771, 258, 8, 8, 48⟩,
  ⟨771, 512, 8, 8, 32⟩,
  ⟨771, 513, 6, 10, 48⟩,
  ⟨771, 514, 8, 8, 50⟩,
  ⟨771, 768, 8, 8, 50⟩,
  ⟨771, 770, 8, 10, 54⟩,
  ⟨772, 4, 8, 8, 28⟩,
  ⟨772, 256, 8, 8, 28⟩,
  ⟨772, 260, 8, 8, 36⟩,
  ⟨772, 512, 8, 10, 26⟩,
  ⟨772, 516, 8, 10, 36⟩,
  ⟨772, 768, 8, 10, 36⟩,
  ⟨772, 772, 0, 10, 30⟩,
  ⟨773, 1, 8, 6, 34⟩,
  ⟨773, 4, 8, 6, 32⟩,
  ⟨773, 5, 8, 8, 50⟩,
  ⟨773, 256, 8, 8, 34⟩,
  ⟨773, 260, 8, 8, 50⟩,
  ⟨773, 512, 8, 8, 34⟩,
  ⟨773, 513, 6, 8, 50⟩,
  ⟨773, 516, 6, 8, 50⟩,
  ⟨773, 517, 6, 10, 54⟩,
  ⟨773, 768, 6, 10, 46⟩,
  ⟨773, 772, 6, 10, 50⟩,
  ⟨774, 2, 8, 6, 34⟩,
  ⟨774, 4, 8, 8, 34⟩,
  ⟨774, 256, 8, 6, 32⟩,
  ⟨774, 258, 8, 8, 50⟩,
  ⟨774, 260, 8, 8, 50⟩,
  ⟨774, 512, 8, 8, 34⟩,
  ⟨774, 514, 6, 8, 50⟩,
  ⟨774, 516, 6, 10, 46⟩,
  ⟨774, 768, 6, 8, 50⟩,
  ⟨774, 770, 6, 10, 54⟩,
  ⟨774, 772, 6, 10, 50⟩,
  ⟨775, 1, 6, 6, 36⟩,
  ⟨775, 2, 6, 6, 36⟩,
  ⟨775, 4, 6, 6, 36⟩,
  ⟨775, 5, 6, 8, 56⟩,
  ⟨775, 256, 6, 6, 36⟩,
  ⟨775, 258, 6, 8, 56⟩,
  ⟨775, 260, 6, 6, 56⟩,
  ⟨775, 512, 6, 6, 36⟩,
  ⟨775, 513, 6, 8, 56⟩,
  ⟨775, 514, 6, 8, 56⟩,
  ⟨775, 516, 6, 8, 56⟩,
  ⟨775, 517, 6, 10, 68⟩,
  ⟨775, 768, 6, 8, 56⟩,
  ⟨775, 770, 6, 10, 68⟩,
  ⟨775, 772, 6, 8, 66⟩,
  ⟨776, 8, 10, 8, 28⟩,
  ⟨776, 256, 10, 8, 28⟩,
  ⟨776, 264, 10, 8, 36⟩,
  ⟨776, 512, 8, 10, 26⟩,
  ⟨776, 520, 6, 10, 36⟩,
  ⟨776, 768, 6, 10, 36⟩,
  ⟨776, 776, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range768Keys : erdos1011PriceS10A5L9Range768Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range768Domain 768 9 := by decide +kernel

theorem erdos1011PriceS10A5L9Range768Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range768Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range768 {R J : Nat}
    (hR : 768 ≤ R ∧ R < 777) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range768Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range768Keys erdos1011PriceS10A5L9Range768Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range768
