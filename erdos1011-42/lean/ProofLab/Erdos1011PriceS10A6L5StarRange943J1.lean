import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange943J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange943J1Table : List Erdos1011PriceWitness := [
  ⟨943, 641, 4, 6, 90⟩,
  ⟨943, 642, 4, 8, 92⟩,
  ⟨943, 644, 4, 8, 92⟩,
  ⟨943, 645, 4, 8, 106⟩,
  ⟨943, 648, 4, 6, 90⟩,
  ⟨943, 649, 4, 8, 106⟩,
  ⟨943, 650, 4, 8, 106⟩,
  ⟨943, 672, 4, 8, 92⟩,
  ⟨943, 673, 3, 9, 106⟩,
  ⟨943, 674, 3, 10, 104⟩,
  ⟨943, 676, 3, 10, 104⟩,
  ⟨943, 677, 3, 10, 112⟩,
  ⟨943, 680, 3, 9, 106⟩,
  ⟨943, 681, 3, 10, 116⟩,
  ⟨943, 682, 3, 10, 112⟩,
  ⟨943, 768, 4, 6, 70⟩,
  ⟨943, 769, 4, 6, 90⟩,
  ⟨943, 770, 4, 8, 92⟩,
  ⟨943, 772, 4, 8, 92⟩,
  ⟨943, 773, 4, 8, 106⟩,
  ⟨943, 776, 4, 6, 90⟩,
  ⟨943, 777, 4, 8, 106⟩,
  ⟨943, 778, 4, 8, 106⟩,
  ⟨943, 800, 4, 8, 92⟩,
  ⟨943, 801, 3, 9, 106⟩,
  ⟨943, 802, 3, 10, 104⟩,
  ⟨943, 804, 3, 10, 104⟩,
  ⟨943, 805, 3, 10, 112⟩,
  ⟨943, 808, 3, 9, 106⟩,
  ⟨943, 809, 3, 10, 116⟩,
  ⟨943, 810, 3, 10, 112⟩,
  ⟨943, 896, 4, 8, 92⟩,
  ⟨943, 897, 3, 9, 106⟩,
  ⟨943, 898, 3, 10, 104⟩,
  ⟨943, 900, 3, 10, 104⟩,
  ⟨943, 901, 3, 10, 112⟩,
  ⟨943, 904, 3, 9, 106⟩,
  ⟨943, 905, 3, 10, 116⟩,
  ⟨943, 906, 3, 10, 112⟩,
  ⟨943, 928, 2, 10, 100⟩,
  ⟨943, 929, 2, 10, 104⟩,
  ⟨943, 930, 2, 12, 106⟩,
  ⟨943, 932, 2, 12, 106⟩,
  ⟨943, 933, 0, 12, 104⟩,
  ⟨943, 936, 2, 10, 104⟩,
  ⟨943, 937, 0, 12, 104⟩,
  ⟨943, 938, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange943J1Keys : erdos1011PriceS10A6L5StarRange943J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange943J1Domain 943 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange943J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange943J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange943J1 {R J : Nat}
    (hR : 943 ≤ R ∧ R < 944) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange943J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange943J1Keys erdos1011PriceS10A6L5StarRange943J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange943J1
