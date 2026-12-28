import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range823Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range823Table : List Erdos1011PriceWitness := [
  ⟨823, 1, 4, 6, 42⟩,
  ⟨823, 2, 4, 6, 42⟩,
  ⟨823, 4, 6, 4, 40⟩,
  ⟨823, 5, 4, 6, 64⟩,
  ⟨823, 16, 6, 4, 40⟩,
  ⟨823, 17, 4, 6, 64⟩,
  ⟨823, 18, 4, 6, 64⟩,
  ⟨823, 20, 4, 4, 68⟩,
  ⟨823, 21, 4, 6, 82⟩,
  ⟨823, 32, 6, 4, 42⟩,
  ⟨823, 33, 4, 6, 64⟩,
  ⟨823, 34, 4, 6, 64⟩,
  ⟨823, 36, 4, 4, 66⟩,
  ⟨823, 37, 4, 6, 80⟩,
  ⟨823, 256, 6, 4, 42⟩,
  ⟨823, 258, 4, 6, 64⟩,
  ⟨823, 260, 4, 4, 66⟩,
  ⟨823, 272, 4, 4, 66⟩,
  ⟨823, 274, 4, 6, 80⟩,
  ⟨823, 276, 4, 6, 82⟩,
  ⟨823, 288, 4, 6, 64⟩,
  ⟨823, 290, 4, 6, 80⟩,
  ⟨823, 292, 4, 6, 78⟩,
  ⟨823, 512, 4, 6, 42⟩,
  ⟨823, 513, 4, 6, 64⟩,
  ⟨823, 514, 4, 6, 64⟩,
  ⟨823, 516, 4, 6, 64⟩,
  ⟨823, 517, 4, 8, 80⟩,
  ⟨823, 528, 4, 6, 64⟩,
  ⟨823, 529, 4, 8, 80⟩,
  ⟨823, 530, 4, 8, 80⟩,
  ⟨823, 532, 4, 6, 82⟩,
  ⟨823, 533, 4, 8, 92⟩,
  ⟨823, 544, 4, 6, 64⟩,
  ⟨823, 545, 4, 8, 80⟩,
  ⟨823, 546, 3, 8, 80⟩,
  ⟨823, 548, 4, 6, 80⟩,
  ⟨823, 549, 3, 8, 90⟩,
  ⟨823, 768, 4, 6, 64⟩,
  ⟨823, 770, 4, 8, 80⟩,
  ⟨823, 772, 4, 6, 80⟩,
  ⟨823, 784, 4, 6, 80⟩,
  ⟨823, 786, 3, 8, 90⟩,
  ⟨823, 788, 4, 8, 92⟩,
  ⟨823, 800, 4, 6, 80⟩,
  ⟨823, 802, 3, 8, 87⟩,
  ⟨823, 804, 3, 8, 88⟩,
  ⟨824, 8, 8, 6, 38⟩,
  ⟨824, 16, 6, 8, 38⟩,
  ⟨824, 32, 6, 6, 40⟩,
  ⟨824, 40, 6, 8, 60⟩,
  ⟨824, 256, 8, 6, 38⟩,
  ⟨824, 264, 6, 6, 60⟩,
  ⟨824, 272, 6, 8, 58⟩,
  ⟨824, 288, 6, 6, 58⟩,
  ⟨824, 296, 6, 8, 68⟩,
  ⟨824, 512, 6, 8, 38⟩,
  ⟨824, 520, 6, 8, 58⟩,
  ⟨824, 528, 6, 8, 58⟩,
  ⟨824, 544, 6, 8, 58⟩,
  ⟨824, 552, 6, 8, 70⟩,
  ⟨824, 768, 6, 8, 58⟩,
  ⟨824, 776, 6, 8, 68⟩,
  ⟨824, 784, 6, 10, 68⟩,
  ⟨824, 800, 6, 8, 66⟩,
  ⟨824, 808, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range823Keys : erdos1011PriceS10A5L9Range823Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range823Domain 823 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range823Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range823Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range823 {R J : Nat}
    (hR : 823 ≤ R ∧ R < 825) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range823Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range823Keys erdos1011PriceS10A5L9Range823Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range823
