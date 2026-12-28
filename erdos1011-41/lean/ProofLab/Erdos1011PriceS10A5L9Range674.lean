import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range674Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range674Table : List Erdos1011PriceWitness := [
  ⟨674, 2, 8, 8, 36⟩,
  ⟨674, 32, 8, 6, 34⟩,
  ⟨674, 34, 8, 8, 52⟩,
  ⟨674, 128, 8, 6, 36⟩,
  ⟨674, 130, 8, 8, 52⟩,
  ⟨674, 160, 8, 8, 52⟩,
  ⟨674, 162, 8, 8, 52⟩,
  ⟨674, 512, 6, 10, 34⟩,
  ⟨674, 514, 6, 10, 46⟩,
  ⟨674, 544, 6, 8, 50⟩,
  ⟨674, 546, 6, 10, 50⟩,
  ⟨674, 640, 6, 10, 48⟩,
  ⟨674, 642, 6, 10, 48⟩,
  ⟨674, 672, 6, 10, 52⟩,
  ⟨674, 674, 0, 10, 40⟩,
  ⟨675, 1, 8, 6, 42⟩,
  ⟨675, 2, 8, 8, 42⟩,
  ⟨675, 32, 8, 6, 40⟩,
  ⟨675, 33, 8, 6, 64⟩,
  ⟨675, 34, 8, 8, 66⟩,
  ⟨675, 128, 8, 4, 40⟩,
  ⟨675, 129, 8, 6, 66⟩,
  ⟨675, 130, 8, 6, 66⟩,
  ⟨675, 160, 8, 6, 62⟩,
  ⟨675, 161, 8, 8, 74⟩,
  ⟨675, 162, 8, 8, 74⟩,
  ⟨675, 512, 6, 8, 40⟩,
  ⟨675, 513, 6, 8, 60⟩,
  ⟨675, 514, 6, 10, 58⟩,
  ⟨675, 544, 6, 8, 60⟩,
  ⟨675, 545, 6, 8, 68⟩,
  ⟨675, 546, 4, 10, 68⟩,
  ⟨675, 640, 6, 8, 60⟩,
  ⟨675, 641, 6, 8, 70⟩,
  ⟨675, 642, 6, 8, 68⟩,
  ⟨675, 672, 6, 8, 68⟩,
  ⟨675, 673, 6, 10, 68⟩,
  ⟨675, 674, 6, 10, 66⟩,
  ⟨676, 4, 8, 8, 36⟩,
  ⟨676, 32, 8, 6, 36⟩,
  ⟨676, 36, 8, 8, 52⟩,
  ⟨676, 128, 8, 6, 34⟩,
  ⟨676, 132, 8, 8, 52⟩,
  ⟨676, 160, 8, 8, 52⟩,
  ⟨676, 164, 8, 8, 52⟩,
  ⟨676, 512, 6, 10, 34⟩,
  ⟨676, 516, 6, 10, 46⟩,
  ⟨676, 544, 6, 10, 48⟩,
  ⟨676, 548, 6, 10, 48⟩,
  ⟨676, 640, 6, 8, 50⟩,
  ⟨676, 644, 6, 10, 50⟩,
  ⟨676, 672, 6, 10, 52⟩,
  ⟨676, 676, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range674Keys : erdos1011PriceS10A5L9Range674Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range674Domain 674 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range674Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range674Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range674 {R J : Nat}
    (hR : 674 ≤ R ∧ R < 677) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range674Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range674Keys erdos1011PriceS10A5L9Range674Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range674
