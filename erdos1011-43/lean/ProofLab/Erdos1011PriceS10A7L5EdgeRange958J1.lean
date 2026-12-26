import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange958J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange958J1Table : List Erdos1011PriceWitness := [
  ⟨958, 642, 4, 6, 90⟩,
  ⟨958, 644, 4, 8, 92⟩,
  ⟨958, 648, 4, 8, 92⟩,
  ⟨958, 650, 4, 8, 106⟩,
  ⟨958, 656, 4, 6, 90⟩,
  ⟨958, 658, 4, 8, 106⟩,
  ⟨958, 660, 4, 8, 106⟩,
  ⟨958, 672, 4, 8, 92⟩,
  ⟨958, 674, 3, 9, 106⟩,
  ⟨958, 676, 3, 10, 105⟩,
  ⟨958, 680, 3, 10, 105⟩,
  ⟨958, 682, 3, 10, 114⟩,
  ⟨958, 688, 3, 9, 106⟩,
  ⟨958, 690, 3, 10, 117⟩,
  ⟨958, 692, 3, 10, 114⟩,
  ⟨958, 768, 4, 6, 70⟩,
  ⟨958, 770, 4, 6, 90⟩,
  ⟨958, 772, 4, 8, 92⟩,
  ⟨958, 776, 4, 8, 92⟩,
  ⟨958, 778, 4, 8, 106⟩,
  ⟨958, 784, 4, 6, 90⟩,
  ⟨958, 786, 4, 8, 106⟩,
  ⟨958, 788, 4, 8, 106⟩,
  ⟨958, 800, 4, 8, 92⟩,
  ⟨958, 802, 3, 9, 106⟩,
  ⟨958, 804, 3, 10, 105⟩,
  ⟨958, 808, 3, 10, 105⟩,
  ⟨958, 810, 3, 10, 114⟩,
  ⟨958, 816, 3, 9, 106⟩,
  ⟨958, 818, 3, 10, 117⟩,
  ⟨958, 820, 3, 10, 114⟩,
  ⟨958, 896, 4, 8, 92⟩,
  ⟨958, 898, 3, 9, 106⟩,
  ⟨958, 900, 3, 10, 105⟩,
  ⟨958, 904, 3, 10, 105⟩,
  ⟨958, 906, 3, 10, 114⟩,
  ⟨958, 912, 3, 9, 106⟩,
  ⟨958, 914, 3, 10, 117⟩,
  ⟨958, 916, 3, 10, 114⟩,
  ⟨958, 928, 2, 10, 104⟩,
  ⟨958, 930, 2, 12, 110⟩,
  ⟨958, 932, 2, 12, 108⟩,
  ⟨958, 936, 2, 12, 108⟩,
  ⟨958, 938, 1, 12, 112⟩,
  ⟨958, 944, 2, 12, 110⟩,
  ⟨958, 946, 0, 12, 114⟩,
  ⟨958, 948, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange958J1Keys : erdos1011PriceS10A7L5EdgeRange958J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange958J1Domain 958 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange958J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange958J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange958J1 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange958J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange958J1Keys erdos1011PriceS10A7L5EdgeRange958J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange958J1
