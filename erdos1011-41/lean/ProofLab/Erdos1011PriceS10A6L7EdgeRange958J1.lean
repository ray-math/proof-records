import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange958J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (776 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange958J1Table : List Erdos1011PriceWitness := [
  ⟨958, 776, 3, 7, 76⟩,
  ⟨958, 778, 3, 8, 90⟩,
  ⟨958, 784, 3, 7, 76⟩,
  ⟨958, 786, 3, 8, 90⟩,
  ⟨958, 788, 3, 8, 92⟩,
  ⟨958, 800, 3, 7, 76⟩,
  ⟨958, 802, 3, 7, 87⟩,
  ⟨958, 804, 3, 8, 90⟩,
  ⟨958, 808, 3, 8, 90⟩,
  ⟨958, 810, 3, 9, 99⟩,
  ⟨958, 896, 3, 7, 76⟩,
  ⟨958, 898, 3, 8, 91⟩,
  ⟨958, 900, 2, 10, 90⟩,
  ⟨958, 904, 2, 8, 92⟩,
  ⟨958, 906, 2, 10, 98⟩,
  ⟨958, 912, 2, 10, 90⟩,
  ⟨958, 914, 2, 10, 96⟩,
  ⟨958, 916, 2, 10, 96⟩,
  ⟨958, 928, 3, 8, 91⟩,
  ⟨958, 930, 2, 10, 96⟩,
  ⟨958, 932, 2, 10, 96⟩,
  ⟨958, 936, 2, 10, 98⟩,
  ⟨958, 938, 2, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange958J1Keys : erdos1011PriceS10A6L7EdgeRange958J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange958J1Domain 958 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange958J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange958J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange958J1 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 776 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange958J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange958J1Keys erdos1011PriceS10A6L7EdgeRange958J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange958J1
