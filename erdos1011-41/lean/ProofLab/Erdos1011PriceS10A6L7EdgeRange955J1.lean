import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange955J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange955J1Table : List Erdos1011PriceWitness := [
  ⟨955, 656, 3, 8, 81⟩,
  ⟨955, 657, 3, 8, 94⟩,
  ⟨955, 658, 3, 8, 94⟩,
  ⟨955, 672, 3, 7, 83⟩,
  ⟨955, 673, 3, 8, 97⟩,
  ⟨955, 674, 3, 7, 94⟩,
  ⟨955, 680, 3, 7, 94⟩,
  ⟨955, 681, 3, 8, 104⟩,
  ⟨955, 682, 3, 8, 104⟩,
  ⟨955, 768, 4, 6, 66⟩,
  ⟨955, 769, 3, 7, 83⟩,
  ⟨955, 770, 3, 7, 83⟩,
  ⟨955, 776, 3, 7, 83⟩,
  ⟨955, 777, 3, 7, 94⟩,
  ⟨955, 778, 3, 8, 97⟩,
  ⟨955, 784, 3, 8, 81⟩,
  ⟨955, 785, 3, 8, 94⟩,
  ⟨955, 786, 3, 8, 94⟩,
  ⟨955, 800, 3, 7, 83⟩,
  ⟨955, 801, 3, 8, 97⟩,
  ⟨955, 802, 3, 7, 94⟩,
  ⟨955, 808, 3, 7, 94⟩,
  ⟨955, 809, 3, 8, 104⟩,
  ⟨955, 810, 3, 8, 104⟩,
  ⟨955, 896, 3, 8, 81⟩,
  ⟨955, 897, 2, 10, 90⟩,
  ⟨955, 898, 2, 10, 90⟩,
  ⟨955, 904, 2, 8, 92⟩,
  ⟨955, 905, 2, 10, 94⟩,
  ⟨955, 906, 2, 10, 98⟩,
  ⟨955, 912, 2, 10, 86⟩,
  ⟨955, 913, 2, 10, 92⟩,
  ⟨955, 914, 2, 10, 92⟩,
  ⟨955, 928, 2, 8, 92⟩,
  ⟨955, 929, 2, 10, 98⟩,
  ⟨955, 930, 2, 10, 94⟩,
  ⟨955, 936, 2, 10, 96⟩,
  ⟨955, 937, 2, 10, 100⟩,
  ⟨955, 938, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange955J1Keys : erdos1011PriceS10A6L7EdgeRange955J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange955J1Domain 955 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange955J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange955J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange955J1 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange955J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange955J1Keys erdos1011PriceS10A6L7EdgeRange955J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange955J1
