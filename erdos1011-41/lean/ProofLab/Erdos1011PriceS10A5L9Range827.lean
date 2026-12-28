import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range827Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range827Table : List Erdos1011PriceWitness := [
  ⟨827, 1, 4, 6, 42⟩,
  ⟨827, 2, 6, 4, 40⟩,
  ⟨827, 8, 6, 4, 40⟩,
  ⟨827, 9, 4, 6, 64⟩,
  ⟨827, 10, 4, 4, 68⟩,
  ⟨827, 16, 4, 6, 42⟩,
  ⟨827, 17, 4, 6, 64⟩,
  ⟨827, 18, 4, 6, 64⟩,
  ⟨827, 32, 6, 4, 42⟩,
  ⟨827, 33, 4, 6, 64⟩,
  ⟨827, 34, 4, 4, 66⟩,
  ⟨827, 40, 4, 4, 66⟩,
  ⟨827, 41, 4, 6, 80⟩,
  ⟨827, 42, 4, 6, 82⟩,
  ⟨827, 256, 6, 4, 42⟩,
  ⟨827, 258, 4, 4, 66⟩,
  ⟨827, 264, 4, 4, 66⟩,
  ⟨827, 266, 4, 6, 82⟩,
  ⟨827, 272, 4, 6, 64⟩,
  ⟨827, 274, 4, 6, 80⟩,
  ⟨827, 288, 4, 6, 64⟩,
  ⟨827, 290, 4, 6, 78⟩,
  ⟨827, 296, 4, 6, 78⟩,
  ⟨827, 298, 4, 6, 90⟩,
  ⟨827, 512, 4, 6, 42⟩,
  ⟨827, 513, 4, 6, 64⟩,
  ⟨827, 514, 4, 6, 64⟩,
  ⟨827, 520, 4, 6, 64⟩,
  ⟨827, 521, 4, 8, 80⟩,
  ⟨827, 522, 4, 6, 82⟩,
  ⟨827, 528, 4, 6, 64⟩,
  ⟨827, 529, 3, 8, 78⟩,
  ⟨827, 530, 4, 8, 80⟩,
  ⟨827, 544, 4, 6, 64⟩,
  ⟨827, 545, 4, 8, 80⟩,
  ⟨827, 546, 4, 6, 80⟩,
  ⟨827, 552, 4, 6, 80⟩,
  ⟨827, 553, 3, 8, 90⟩,
  ⟨827, 554, 4, 8, 92⟩,
  ⟨827, 768, 4, 6, 64⟩,
  ⟨827, 770, 4, 6, 80⟩,
  ⟨827, 776, 4, 6, 80⟩,
  ⟨827, 778, 4, 8, 92⟩,
  ⟨827, 784, 4, 8, 80⟩,
  ⟨827, 786, 3, 8, 90⟩,
  ⟨827, 800, 4, 6, 80⟩,
  ⟨827, 802, 4, 8, 88⟩,
  ⟨827, 808, 4, 8, 88⟩,
  ⟨827, 810, 4, 8, 94⟩,
  ⟨828, 4, 6, 6, 36⟩,
  ⟨828, 8, 6, 6, 36⟩,
  ⟨828, 16, 6, 6, 36⟩,
  ⟨828, 20, 6, 6, 64⟩,
  ⟨828, 32, 6, 6, 36⟩,
  ⟨828, 36, 6, 6, 62⟩,
  ⟨828, 40, 6, 6, 64⟩,
  ⟨828, 256, 6, 4, 36⟩,
  ⟨828, 260, 6, 6, 60⟩,
  ⟨828, 264, 6, 6, 62⟩,
  ⟨828, 272, 6, 6, 62⟩,
  ⟨828, 276, 6, 8, 78⟩,
  ⟨828, 288, 6, 6, 60⟩,
  ⟨828, 292, 6, 6, 74⟩,
  ⟨828, 296, 6, 8, 78⟩,
  ⟨828, 512, 6, 6, 36⟩,
  ⟨828, 516, 6, 6, 64⟩,
  ⟨828, 520, 6, 8, 64⟩,
  ⟨828, 528, 6, 8, 64⟩,
  ⟨828, 532, 4, 8, 78⟩,
  ⟨828, 544, 6, 6, 64⟩,
  ⟨828, 548, 4, 8, 80⟩,
  ⟨828, 552, 4, 8, 78⟩,
  ⟨828, 768, 6, 6, 62⟩,
  ⟨828, 772, 6, 8, 78⟩,
  ⟨828, 776, 4, 8, 78⟩,
  ⟨828, 784, 4, 8, 78⟩,
  ⟨828, 788, 4, 8, 84⟩,
  ⟨828, 800, 6, 8, 78⟩,
  ⟨828, 804, 4, 8, 82⟩,
  ⟨828, 808, 4, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range827Keys : erdos1011PriceS10A5L9Range827Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range827Domain 827 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range827Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range827Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range827 {R J : Nat}
    (hR : 827 ≤ R ∧ R < 829) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range827Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range827Keys erdos1011PriceS10A5L9Range827Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range827
