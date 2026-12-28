import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange951J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange951J1Table : List Erdos1011PriceWitness := [
  ⟨951, 641, 4, 8, 92⟩,
  ⟨951, 642, 4, 8, 92⟩,
  ⟨951, 644, 4, 6, 90⟩,
  ⟨951, 645, 4, 8, 106⟩,
  ⟨951, 656, 4, 6, 90⟩,
  ⟨951, 658, 4, 8, 106⟩,
  ⟨951, 660, 4, 8, 106⟩,
  ⟨951, 672, 4, 8, 92⟩,
  ⟨951, 673, 3, 10, 105⟩,
  ⟨951, 674, 3, 10, 105⟩,
  ⟨951, 676, 3, 9, 106⟩,
  ⟨951, 677, 3, 10, 114⟩,
  ⟨951, 688, 3, 9, 106⟩,
  ⟨951, 690, 3, 10, 114⟩,
  ⟨951, 692, 3, 10, 117⟩,
  ⟨951, 768, 4, 6, 70⟩,
  ⟨951, 769, 4, 8, 92⟩,
  ⟨951, 770, 4, 8, 92⟩,
  ⟨951, 772, 4, 6, 90⟩,
  ⟨951, 773, 4, 8, 106⟩,
  ⟨951, 784, 4, 6, 90⟩,
  ⟨951, 786, 4, 8, 106⟩,
  ⟨951, 788, 4, 8, 106⟩,
  ⟨951, 800, 4, 8, 92⟩,
  ⟨951, 801, 3, 10, 105⟩,
  ⟨951, 802, 3, 10, 105⟩,
  ⟨951, 804, 3, 9, 106⟩,
  ⟨951, 805, 3, 10, 114⟩,
  ⟨951, 816, 3, 9, 106⟩,
  ⟨951, 818, 3, 10, 114⟩,
  ⟨951, 820, 3, 10, 117⟩,
  ⟨951, 896, 4, 8, 92⟩,
  ⟨951, 897, 3, 10, 105⟩,
  ⟨951, 898, 3, 10, 105⟩,
  ⟨951, 900, 3, 9, 106⟩,
  ⟨951, 901, 3, 10, 114⟩,
  ⟨951, 912, 3, 9, 106⟩,
  ⟨951, 914, 3, 10, 114⟩,
  ⟨951, 916, 3, 10, 117⟩,
  ⟨951, 928, 2, 10, 104⟩,
  ⟨951, 929, 2, 12, 108⟩,
  ⟨951, 930, 2, 12, 108⟩,
  ⟨951, 932, 2, 12, 110⟩,
  ⟨951, 933, 1, 12, 112⟩,
  ⟨951, 944, 2, 12, 110⟩,
  ⟨951, 946, 1, 12, 112⟩,
  ⟨951, 948, 0, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange951J1Keys : erdos1011PriceS10A7L5EdgeRange951J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange951J1Domain 951 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange951J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange951J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange951J1 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange951J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange951J1Keys erdos1011PriceS10A7L5EdgeRange951J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange951J1
