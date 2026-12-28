import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange955J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange955J1Table : List Erdos1011PriceWitness := [
  ⟨955, 641, 4, 8, 92⟩,
  ⟨955, 642, 4, 6, 90⟩,
  ⟨955, 648, 4, 6, 90⟩,
  ⟨955, 649, 4, 8, 106⟩,
  ⟨955, 650, 4, 8, 106⟩,
  ⟨955, 656, 4, 8, 92⟩,
  ⟨955, 658, 4, 8, 106⟩,
  ⟨955, 672, 4, 8, 92⟩,
  ⟨955, 673, 3, 10, 105⟩,
  ⟨955, 674, 3, 9, 106⟩,
  ⟨955, 680, 3, 9, 106⟩,
  ⟨955, 681, 3, 10, 114⟩,
  ⟨955, 682, 3, 10, 117⟩,
  ⟨955, 688, 3, 10, 105⟩,
  ⟨955, 690, 3, 10, 114⟩,
  ⟨955, 768, 4, 6, 70⟩,
  ⟨955, 769, 4, 8, 92⟩,
  ⟨955, 770, 4, 6, 90⟩,
  ⟨955, 776, 4, 6, 90⟩,
  ⟨955, 777, 4, 8, 106⟩,
  ⟨955, 778, 4, 8, 106⟩,
  ⟨955, 784, 4, 8, 92⟩,
  ⟨955, 786, 4, 8, 106⟩,
  ⟨955, 800, 4, 8, 92⟩,
  ⟨955, 801, 3, 10, 105⟩,
  ⟨955, 802, 3, 9, 106⟩,
  ⟨955, 808, 3, 9, 106⟩,
  ⟨955, 809, 3, 10, 114⟩,
  ⟨955, 810, 3, 10, 117⟩,
  ⟨955, 816, 3, 10, 105⟩,
  ⟨955, 818, 3, 10, 114⟩,
  ⟨955, 896, 4, 8, 92⟩,
  ⟨955, 897, 3, 10, 105⟩,
  ⟨955, 898, 3, 9, 106⟩,
  ⟨955, 904, 3, 9, 106⟩,
  ⟨955, 905, 3, 10, 114⟩,
  ⟨955, 906, 3, 10, 117⟩,
  ⟨955, 912, 3, 10, 105⟩,
  ⟨955, 914, 3, 10, 114⟩,
  ⟨955, 928, 2, 10, 104⟩,
  ⟨955, 929, 2, 12, 108⟩,
  ⟨955, 930, 2, 12, 110⟩,
  ⟨955, 936, 2, 12, 110⟩,
  ⟨955, 937, 1, 12, 112⟩,
  ⟨955, 938, 0, 12, 114⟩,
  ⟨955, 944, 2, 12, 108⟩,
  ⟨955, 946, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange955J1Keys : erdos1011PriceS10A7L5EdgeRange955J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange955J1Domain 955 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange955J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange955J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange955J1 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange955J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange955J1Keys erdos1011PriceS10A7L5EdgeRange955J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange955J1
