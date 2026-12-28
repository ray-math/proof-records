import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1017J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (777 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1017J1Table : List Erdos1011PriceWitness := [
  ⟨1017, 777, 3, 7, 87⟩,
  ⟨1017, 784, 3, 7, 76⟩,
  ⟨1017, 785, 3, 8, 90⟩,
  ⟨1017, 800, 3, 7, 76⟩,
  ⟨1017, 801, 3, 8, 90⟩,
  ⟨1017, 808, 3, 8, 90⟩,
  ⟨1017, 809, 3, 9, 99⟩,
  ⟨1017, 832, 3, 7, 76⟩,
  ⟨1017, 840, 3, 8, 90⟩,
  ⟨1017, 848, 3, 8, 92⟩,
  ⟨1017, 896, 3, 7, 76⟩,
  ⟨1017, 897, 3, 8, 91⟩,
  ⟨1017, 904, 3, 8, 91⟩,
  ⟨1017, 905, 2, 10, 96⟩,
  ⟨1017, 912, 2, 10, 90⟩,
  ⟨1017, 913, 2, 10, 96⟩,
  ⟨1017, 928, 2, 8, 92⟩,
  ⟨1017, 929, 2, 10, 98⟩,
  ⟨1017, 936, 2, 10, 98⟩,
  ⟨1017, 937, 2, 10, 102⟩,
  ⟨1017, 960, 2, 10, 90⟩,
  ⟨1017, 968, 2, 10, 96⟩,
  ⟨1017, 976, 2, 10, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange1017J1Keys : erdos1011PriceS10A6L7EdgeRange1017J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1017J1Domain 1017 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1017J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1017J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1017J1 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 777 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1017J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1017J1Keys erdos1011PriceS10A6L7EdgeRange1017J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1017J1
