import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange943J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 641, 3, 7, 88⟩,
  ⟨943, 642, 3, 8, 86⟩,
  ⟨943, 644, 3, 8, 86⟩,
  ⟨943, 645, 3, 8, 99⟩,
  ⟨943, 648, 3, 7, 88⟩,
  ⟨943, 649, 3, 7, 99⟩,
  ⟨943, 650, 3, 8, 99⟩,
  ⟨943, 672, 4, 6, 86⟩,
  ⟨943, 673, 3, 7, 99⟩,
  ⟨943, 674, 3, 8, 97⟩,
  ⟨943, 676, 3, 8, 97⟩,
  ⟨943, 677, 3, 9, 106⟩,
  ⟨943, 680, 3, 7, 99⟩,
  ⟨943, 681, 3, 8, 107⟩,
  ⟨943, 682, 3, 9, 106⟩,
  ⟨943, 768, 4, 6, 68⟩,
  ⟨943, 769, 3, 7, 88⟩,
  ⟨943, 770, 3, 8, 86⟩,
  ⟨943, 772, 3, 8, 86⟩,
  ⟨943, 773, 3, 8, 99⟩,
  ⟨943, 776, 3, 7, 88⟩,
  ⟨943, 777, 3, 7, 99⟩,
  ⟨943, 778, 3, 8, 99⟩,
  ⟨943, 800, 4, 6, 86⟩,
  ⟨943, 801, 3, 7, 99⟩,
  ⟨943, 802, 3, 8, 97⟩,
  ⟨943, 804, 3, 8, 97⟩,
  ⟨943, 805, 3, 9, 106⟩,
  ⟨943, 808, 3, 7, 99⟩,
  ⟨943, 809, 3, 8, 107⟩,
  ⟨943, 810, 3, 9, 106⟩,
  ⟨943, 896, 2, 8, 84⟩,
  ⟨943, 897, 2, 10, 92⟩,
  ⟨943, 898, 2, 10, 88⟩,
  ⟨943, 900, 2, 10, 88⟩,
  ⟨943, 901, 2, 10, 96⟩,
  ⟨943, 904, 2, 10, 92⟩,
  ⟨943, 905, 2, 10, 96⟩,
  ⟨943, 906, 2, 10, 96⟩,
  ⟨943, 928, 2, 8, 94⟩,
  ⟨943, 929, 2, 10, 100⟩,
  ⟨943, 930, 2, 10, 96⟩,
  ⟨943, 932, 2, 10, 96⟩,
  ⟨943, 933, 1, 10, 102⟩,
  ⟨943, 936, 2, 10, 100⟩,
  ⟨943, 937, 2, 10, 102⟩,
  ⟨943, 938, 1, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange943J1Keys : erdos1011PriceS10A6L7EdgeRange943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange943J1Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange943J1Keys erdos1011PriceS10A6L7EdgeRange943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange943J1
