import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange957J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 641, 4, 6, 86⟩,
  ⟨957, 644, 3, 7, 88⟩,
  ⟨957, 645, 3, 7, 99⟩,
  ⟨957, 648, 3, 8, 86⟩,
  ⟨957, 649, 3, 8, 97⟩,
  ⟨957, 656, 3, 8, 86⟩,
  ⟨957, 657, 3, 8, 97⟩,
  ⟨957, 660, 3, 8, 99⟩,
  ⟨957, 661, 3, 9, 106⟩,
  ⟨957, 672, 3, 7, 88⟩,
  ⟨957, 673, 3, 7, 99⟩,
  ⟨957, 676, 3, 7, 99⟩,
  ⟨957, 677, 3, 8, 107⟩,
  ⟨957, 680, 3, 8, 99⟩,
  ⟨957, 681, 3, 9, 106⟩,
  ⟨957, 768, 4, 6, 68⟩,
  ⟨957, 769, 4, 6, 86⟩,
  ⟨957, 772, 3, 7, 88⟩,
  ⟨957, 773, 3, 7, 99⟩,
  ⟨957, 776, 3, 8, 86⟩,
  ⟨957, 777, 3, 8, 97⟩,
  ⟨957, 784, 3, 8, 86⟩,
  ⟨957, 785, 3, 8, 97⟩,
  ⟨957, 788, 3, 8, 99⟩,
  ⟨957, 789, 3, 9, 106⟩,
  ⟨957, 800, 3, 7, 88⟩,
  ⟨957, 801, 3, 7, 99⟩,
  ⟨957, 804, 3, 7, 99⟩,
  ⟨957, 805, 3, 8, 107⟩,
  ⟨957, 808, 3, 8, 99⟩,
  ⟨957, 809, 3, 9, 106⟩,
  ⟨957, 896, 2, 8, 84⟩,
  ⟨957, 897, 2, 8, 94⟩,
  ⟨957, 900, 2, 10, 92⟩,
  ⟨957, 901, 2, 10, 100⟩,
  ⟨957, 904, 2, 10, 88⟩,
  ⟨957, 905, 2, 10, 96⟩,
  ⟨957, 912, 2, 10, 88⟩,
  ⟨957, 913, 2, 10, 96⟩,
  ⟨957, 916, 2, 10, 96⟩,
  ⟨957, 917, 1, 10, 102⟩,
  ⟨957, 928, 2, 10, 92⟩,
  ⟨957, 929, 2, 10, 100⟩,
  ⟨957, 932, 2, 10, 96⟩,
  ⟨957, 933, 2, 10, 102⟩,
  ⟨957, 936, 2, 10, 96⟩,
  ⟨957, 937, 1, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange957J1Keys : erdos1011PriceS10A6L7EdgeRange957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange957J1Domain 957 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange957J1Keys erdos1011PriceS10A6L7EdgeRange957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange957J1
