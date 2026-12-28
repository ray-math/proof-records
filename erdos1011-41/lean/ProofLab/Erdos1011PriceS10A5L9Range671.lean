import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range671Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range671Table : List Erdos1011PriceWitness := [
  ⟨671, 1, 6, 4, 40⟩,
  ⟨671, 2, 6, 6, 42⟩,
  ⟨671, 4, 6, 6, 42⟩,
  ⟨671, 5, 4, 6, 66⟩,
  ⟨671, 8, 6, 6, 42⟩,
  ⟨671, 9, 4, 6, 66⟩,
  ⟨671, 10, 4, 6, 66⟩,
  ⟨671, 16, 6, 4, 42⟩,
  ⟨671, 17, 4, 4, 68⟩,
  ⟨671, 18, 4, 6, 66⟩,
  ⟨671, 20, 4, 6, 66⟩,
  ⟨671, 21, 4, 6, 82⟩,
  ⟨671, 128, 6, 2, 40⟩,
  ⟨671, 129, 4, 4, 68⟩,
  ⟨671, 130, 4, 6, 66⟩,
  ⟨671, 132, 4, 6, 66⟩,
  ⟨671, 133, 4, 6, 82⟩,
  ⟨671, 136, 4, 6, 66⟩,
  ⟨671, 137, 4, 6, 82⟩,
  ⟨671, 138, 4, 6, 82⟩,
  ⟨671, 144, 4, 4, 66⟩,
  ⟨671, 145, 4, 6, 82⟩,
  ⟨671, 146, 4, 6, 80⟩,
  ⟨671, 148, 4, 6, 80⟩,
  ⟨671, 149, 4, 6, 92⟩,
  ⟨671, 512, 6, 6, 42⟩,
  ⟨671, 513, 4, 6, 66⟩,
  ⟨671, 514, 4, 6, 66⟩,
  ⟨671, 516, 4, 6, 66⟩,
  ⟨671, 517, 4, 8, 82⟩,
  ⟨671, 520, 4, 6, 66⟩,
  ⟨671, 521, 4, 8, 82⟩,
  ⟨671, 522, 4, 8, 82⟩,
  ⟨671, 528, 4, 6, 66⟩,
  ⟨671, 529, 4, 6, 82⟩,
  ⟨671, 530, 4, 8, 82⟩,
  ⟨671, 532, 4, 8, 82⟩,
  ⟨671, 533, 4, 8, 92⟩,
  ⟨671, 640, 4, 6, 66⟩,
  ⟨671, 641, 4, 6, 82⟩,
  ⟨671, 642, 4, 6, 82⟩,
  ⟨671, 644, 4, 6, 82⟩,
  ⟨671, 645, 4, 8, 92⟩,
  ⟨671, 648, 4, 6, 82⟩,
  ⟨671, 649, 4, 8, 92⟩,
  ⟨671, 650, 3, 8, 92⟩,
  ⟨671, 656, 4, 6, 80⟩,
  ⟨671, 657, 4, 6, 92⟩,
  ⟨671, 658, 3, 8, 90⟩,
  ⟨671, 660, 4, 8, 90⟩,
  ⟨671, 661, 4, 8, 96⟩,
  ⟨672, 32, 10, 6, 28⟩,
  ⟨672, 128, 10, 6, 28⟩,
  ⟨672, 160, 10, 8, 36⟩,
  ⟨672, 512, 6, 10, 26⟩,
  ⟨672, 544, 6, 10, 34⟩,
  ⟨672, 640, 6, 10, 34⟩,
  ⟨672, 672, 0, 10, 30⟩,
  ⟨673, 1, 8, 6, 38⟩,
  ⟨673, 32, 8, 6, 38⟩,
  ⟨673, 33, 8, 6, 54⟩,
  ⟨673, 128, 8, 6, 36⟩,
  ⟨673, 129, 8, 6, 54⟩,
  ⟨673, 160, 8, 6, 54⟩,
  ⟨673, 161, 8, 8, 54⟩,
  ⟨673, 512, 6, 10, 32⟩,
  ⟨673, 513, 6, 10, 46⟩,
  ⟨673, 544, 6, 10, 46⟩,
  ⟨673, 545, 4, 10, 48⟩,
  ⟨673, 640, 6, 10, 48⟩,
  ⟨673, 641, 6, 10, 50⟩,
  ⟨673, 672, 6, 10, 50⟩,
  ⟨673, 673, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L9Range671Keys : erdos1011PriceS10A5L9Range671Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range671Domain 671 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range671Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range671Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range671 {R J : Nat}
    (hR : 671 ≤ R ∧ R < 674) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range671Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range671Keys erdos1011PriceS10A5L9Range671Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range671
