import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range799Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range799Table : List Erdos1011PriceWitness := [
  ⟨799, 1, 4, 4, 38⟩,
  ⟨799, 2, 4, 4, 38⟩,
  ⟨799, 4, 4, 4, 38⟩,
  ⟨799, 5, 4, 6, 60⟩,
  ⟨799, 8, 4, 4, 38⟩,
  ⟨799, 9, 4, 6, 60⟩,
  ⟨799, 10, 4, 6, 60⟩,
  ⟨799, 16, 4, 4, 38⟩,
  ⟨799, 17, 4, 6, 60⟩,
  ⟨799, 18, 4, 6, 60⟩,
  ⟨799, 20, 4, 6, 60⟩,
  ⟨799, 21, 4, 6, 78⟩,
  ⟨799, 256, 4, 4, 38⟩,
  ⟨799, 258, 4, 6, 60⟩,
  ⟨799, 260, 4, 6, 60⟩,
  ⟨799, 264, 4, 6, 60⟩,
  ⟨799, 266, 4, 6, 78⟩,
  ⟨799, 272, 4, 4, 60⟩,
  ⟨799, 274, 4, 6, 76⟩,
  ⟨799, 276, 4, 6, 76⟩,
  ⟨799, 512, 4, 4, 38⟩,
  ⟨799, 513, 4, 6, 60⟩,
  ⟨799, 514, 4, 6, 60⟩,
  ⟨799, 516, 4, 6, 60⟩,
  ⟨799, 517, 4, 8, 78⟩,
  ⟨799, 520, 4, 6, 60⟩,
  ⟨799, 521, 3, 8, 78⟩,
  ⟨799, 522, 4, 8, 78⟩,
  ⟨799, 528, 4, 6, 60⟩,
  ⟨799, 529, 4, 6, 78⟩,
  ⟨799, 530, 4, 6, 78⟩,
  ⟨799, 532, 4, 6, 78⟩,
  ⟨799, 533, 3, 8, 90⟩,
  ⟨799, 768, 4, 6, 60⟩,
  ⟨799, 770, 4, 6, 78⟩,
  ⟨799, 772, 4, 6, 78⟩,
  ⟨799, 776, 4, 6, 78⟩,
  ⟨799, 778, 3, 8, 90⟩,
  ⟨799, 784, 4, 6, 76⟩,
  ⟨799, 786, 4, 8, 88⟩,
  ⟨799, 788, 4, 8, 88⟩,
  ⟨800, 32, 8, 8, 28⟩,
  ⟨800, 256, 8, 8, 28⟩,
  ⟨800, 288, 8, 8, 36⟩,
  ⟨800, 512, 8, 10, 26⟩,
  ⟨800, 544, 8, 10, 36⟩,
  ⟨800, 768, 8, 10, 36⟩,
  ⟨800, 800, 0, 10, 30⟩,
  ⟨801, 1, 8, 8, 32⟩,
  ⟨801, 32, 8, 6, 32⟩,
  ⟨801, 33, 8, 8, 48⟩,
  ⟨801, 256, 8, 8, 32⟩,
  ⟨801, 288, 8, 8, 48⟩,
  ⟨801, 512, 8, 8, 32⟩,
  ⟨801, 513, 6, 8, 52⟩,
  ⟨801, 544, 8, 8, 50⟩,
  ⟨801, 545, 6, 10, 54⟩,
  ⟨801, 768, 6, 10, 50⟩,
  ⟨801, 800, 6, 10, 52⟩,
  ⟨802, 2, 8, 6, 34⟩,
  ⟨802, 32, 8, 8, 36⟩,
  ⟨802, 34, 8, 8, 52⟩,
  ⟨802, 256, 8, 6, 36⟩,
  ⟨802, 258, 8, 8, 52⟩,
  ⟨802, 288, 8, 8, 52⟩,
  ⟨802, 290, 8, 8, 52⟩,
  ⟨802, 512, 6, 10, 34⟩,
  ⟨802, 514, 6, 8, 50⟩,
  ⟨802, 544, 6, 10, 46⟩,
  ⟨802, 546, 6, 10, 50⟩,
  ⟨802, 768, 6, 10, 48⟩,
  ⟨802, 770, 6, 10, 52⟩,
  ⟨802, 800, 6, 10, 48⟩,
  ⟨802, 802, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range799Keys : erdos1011PriceS10A5L9Range799Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range799Domain 799 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range799Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range799Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range799 {R J : Nat}
    (hR : 799 ≤ R ∧ R < 803) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range799Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range799Keys erdos1011PriceS10A5L9Range799Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range799
