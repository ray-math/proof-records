import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange957J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 641, 4, 6, 90⟩,
  ⟨957, 644, 4, 6, 90⟩,
  ⟨957, 645, 4, 8, 106⟩,
  ⟨957, 648, 4, 8, 92⟩,
  ⟨957, 649, 4, 8, 106⟩,
  ⟨957, 656, 4, 8, 92⟩,
  ⟨957, 660, 4, 8, 106⟩,
  ⟨957, 672, 4, 8, 92⟩,
  ⟨957, 673, 3, 9, 106⟩,
  ⟨957, 676, 3, 9, 106⟩,
  ⟨957, 677, 3, 10, 117⟩,
  ⟨957, 680, 3, 10, 105⟩,
  ⟨957, 681, 3, 10, 114⟩,
  ⟨957, 688, 3, 10, 105⟩,
  ⟨957, 692, 3, 10, 114⟩,
  ⟨957, 768, 4, 6, 70⟩,
  ⟨957, 769, 4, 6, 90⟩,
  ⟨957, 772, 4, 6, 90⟩,
  ⟨957, 773, 4, 8, 106⟩,
  ⟨957, 776, 4, 8, 92⟩,
  ⟨957, 777, 4, 8, 106⟩,
  ⟨957, 784, 4, 8, 92⟩,
  ⟨957, 788, 4, 8, 106⟩,
  ⟨957, 800, 4, 8, 92⟩,
  ⟨957, 801, 3, 9, 106⟩,
  ⟨957, 804, 3, 9, 106⟩,
  ⟨957, 805, 3, 10, 117⟩,
  ⟨957, 808, 3, 10, 105⟩,
  ⟨957, 809, 3, 10, 114⟩,
  ⟨957, 816, 3, 10, 105⟩,
  ⟨957, 820, 3, 10, 114⟩,
  ⟨957, 896, 4, 8, 92⟩,
  ⟨957, 897, 3, 9, 106⟩,
  ⟨957, 900, 3, 9, 106⟩,
  ⟨957, 901, 3, 10, 117⟩,
  ⟨957, 904, 3, 10, 105⟩,
  ⟨957, 905, 3, 10, 114⟩,
  ⟨957, 912, 3, 10, 105⟩,
  ⟨957, 916, 3, 10, 114⟩,
  ⟨957, 928, 2, 10, 104⟩,
  ⟨957, 929, 2, 12, 110⟩,
  ⟨957, 932, 2, 12, 110⟩,
  ⟨957, 933, 0, 12, 114⟩,
  ⟨957, 936, 2, 12, 108⟩,
  ⟨957, 937, 1, 12, 112⟩,
  ⟨957, 944, 2, 12, 108⟩,
  ⟨957, 948, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange957J1Keys : erdos1011PriceS10A7L5EdgeRange957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange957J1Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange957J1Keys erdos1011PriceS10A7L5EdgeRange957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange957J1
