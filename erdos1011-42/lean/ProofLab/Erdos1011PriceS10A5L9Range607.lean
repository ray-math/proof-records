import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range607Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range607Table : List Erdos1011PriceWitness := [
  ⟨607, 1, 6, 4, 42⟩,
  ⟨607, 2, 6, 6, 42⟩,
  ⟨607, 4, 6, 6, 42⟩,
  ⟨607, 5, 4, 6, 66⟩,
  ⟨607, 8, 6, 6, 42⟩,
  ⟨607, 9, 4, 6, 66⟩,
  ⟨607, 10, 4, 6, 66⟩,
  ⟨607, 16, 6, 4, 40⟩,
  ⟨607, 17, 4, 4, 68⟩,
  ⟨607, 18, 4, 6, 66⟩,
  ⟨607, 20, 4, 6, 66⟩,
  ⟨607, 21, 4, 6, 82⟩,
  ⟨607, 64, 6, 2, 40⟩,
  ⟨607, 65, 4, 4, 66⟩,
  ⟨607, 66, 4, 6, 66⟩,
  ⟨607, 68, 4, 6, 66⟩,
  ⟨607, 69, 4, 6, 80⟩,
  ⟨607, 72, 4, 6, 66⟩,
  ⟨607, 73, 4, 6, 80⟩,
  ⟨607, 74, 4, 6, 82⟩,
  ⟨607, 80, 4, 4, 68⟩,
  ⟨607, 81, 4, 6, 82⟩,
  ⟨607, 82, 4, 6, 82⟩,
  ⟨607, 84, 4, 6, 82⟩,
  ⟨607, 85, 4, 6, 92⟩,
  ⟨607, 512, 6, 6, 42⟩,
  ⟨607, 513, 4, 6, 66⟩,
  ⟨607, 514, 4, 6, 66⟩,
  ⟨607, 516, 4, 6, 66⟩,
  ⟨607, 517, 4, 8, 82⟩,
  ⟨607, 520, 4, 6, 66⟩,
  ⟨607, 521, 4, 8, 82⟩,
  ⟨607, 522, 4, 8, 82⟩,
  ⟨607, 528, 4, 6, 66⟩,
  ⟨607, 529, 4, 6, 82⟩,
  ⟨607, 530, 4, 8, 82⟩,
  ⟨607, 532, 4, 8, 82⟩,
  ⟨607, 533, 4, 8, 92⟩,
  ⟨607, 576, 4, 6, 66⟩,
  ⟨607, 577, 4, 6, 80⟩,
  ⟨607, 578, 4, 6, 82⟩,
  ⟨607, 580, 4, 6, 82⟩,
  ⟨607, 581, 4, 8, 90⟩,
  ⟨607, 584, 4, 6, 82⟩,
  ⟨607, 585, 3, 8, 90⟩,
  ⟨607, 586, 3, 8, 92⟩,
  ⟨607, 592, 4, 6, 82⟩,
  ⟨607, 593, 4, 6, 92⟩,
  ⟨607, 594, 4, 8, 92⟩,
  ⟨607, 596, 4, 8, 92⟩,
  ⟨607, 597, 4, 8, 96⟩,
  ⟨608, 32, 8, 8, 26⟩,
  ⟨608, 64, 8, 8, 26⟩,
  ⟨608, 512, 8, 8, 26⟩,
  ⟨608, 544, 8, 10, 36⟩,
  ⟨608, 576, 8, 10, 36⟩,
  ⟨609, 1, 8, 6, 32⟩,
  ⟨609, 32, 8, 8, 32⟩,
  ⟨609, 33, 8, 8, 48⟩,
  ⟨609, 64, 8, 8, 32⟩,
  ⟨609, 65, 8, 8, 48⟩,
  ⟨609, 512, 8, 8, 32⟩,
  ⟨609, 513, 8, 8, 50⟩,
  ⟨609, 544, 6, 8, 52⟩,
  ⟨609, 545, 6, 10, 54⟩,
  ⟨609, 576, 6, 10, 50⟩,
  ⟨609, 577, 6, 10, 52⟩,
  ⟨610, 2, 8, 6, 32⟩,
  ⟨610, 32, 8, 8, 34⟩,
  ⟨610, 34, 8, 8, 50⟩,
  ⟨610, 64, 8, 8, 34⟩,
  ⟨610, 66, 8, 8, 50⟩,
  ⟨610, 512, 8, 8, 34⟩,
  ⟨610, 514, 6, 8, 50⟩,
  ⟨610, 544, 6, 10, 48⟩,
  ⟨610, 546, 6, 10, 52⟩,
  ⟨610, 576, 6, 10, 48⟩,
  ⟨610, 578, 6, 10, 52⟩]

theorem erdos1011PriceS10A5L9Range607Keys : erdos1011PriceS10A5L9Range607Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range607Domain 607 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range607Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range607Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range607 {R J : Nat}
    (hR : 607 ≤ R ∧ R < 611) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range607Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range607Keys erdos1011PriceS10A5L9Range607Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range607
