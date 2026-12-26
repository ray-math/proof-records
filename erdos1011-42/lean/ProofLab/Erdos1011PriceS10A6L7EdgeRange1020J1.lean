import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1020J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (784 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1020J1Table : List Erdos1011PriceWitness := [
  ⟨1020, 784, 3, 7, 76⟩,
  ⟨1020, 788, 3, 8, 90⟩,
  ⟨1020, 800, 3, 7, 76⟩,
  ⟨1020, 804, 3, 8, 90⟩,
  ⟨1020, 808, 3, 8, 92⟩,
  ⟨1020, 832, 3, 7, 76⟩,
  ⟨1020, 836, 3, 7, 87⟩,
  ⟨1020, 840, 3, 8, 90⟩,
  ⟨1020, 848, 3, 8, 90⟩,
  ⟨1020, 852, 3, 9, 99⟩,
  ⟨1020, 896, 3, 7, 76⟩,
  ⟨1020, 900, 3, 8, 91⟩,
  ⟨1020, 904, 2, 10, 90⟩,
  ⟨1020, 912, 2, 8, 92⟩,
  ⟨1020, 916, 2, 10, 98⟩,
  ⟨1020, 928, 2, 10, 90⟩,
  ⟨1020, 932, 2, 10, 96⟩,
  ⟨1020, 936, 2, 10, 96⟩,
  ⟨1020, 960, 3, 8, 91⟩,
  ⟨1020, 964, 2, 10, 96⟩,
  ⟨1020, 968, 2, 10, 96⟩,
  ⟨1020, 976, 2, 10, 98⟩,
  ⟨1020, 980, 2, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange1020J1Keys : erdos1011PriceS10A6L7EdgeRange1020J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1020J1Domain 1020 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1020J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1020J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1020J1 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 784 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1020J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1020J1Keys erdos1011PriceS10A6L7EdgeRange1020J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1020J1
