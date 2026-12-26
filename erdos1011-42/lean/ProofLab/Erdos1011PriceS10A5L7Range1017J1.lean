import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1017J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (777 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1017J1Table : List Erdos1011PriceWitness := [
  ⟨1017, 777, 3, 7, 87⟩,
  ⟨1017, 784, 3, 7, 76⟩,
  ⟨1017, 785, 3, 8, 89⟩,
  ⟨1017, 800, 3, 7, 76⟩,
  ⟨1017, 801, 3, 8, 89⟩,
  ⟨1017, 808, 3, 8, 89⟩,
  ⟨1017, 809, 3, 8, 97⟩,
  ⟨1017, 832, 3, 7, 76⟩,
  ⟨1017, 840, 3, 8, 89⟩,
  ⟨1017, 848, 3, 8, 90⟩,
  ⟨1017, 896, 3, 7, 76⟩,
  ⟨1017, 897, 2, 8, 88⟩,
  ⟨1017, 904, 2, 8, 88⟩,
  ⟨1017, 905, 2, 8, 92⟩,
  ⟨1017, 912, 2, 8, 86⟩,
  ⟨1017, 913, 2, 10, 94⟩,
  ⟨1017, 928, 2, 8, 88⟩,
  ⟨1017, 929, 2, 10, 96⟩,
  ⟨1017, 936, 2, 10, 96⟩,
  ⟨1017, 960, 2, 8, 86⟩,
  ⟨1017, 968, 2, 10, 94⟩,
  ⟨1017, 976, 2, 10, 92⟩]

theorem erdos1011PriceS10A5L7Range1017J1Keys : erdos1011PriceS10A5L7Range1017J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1017J1Domain 1017 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1017J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1017J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1017J1 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 777 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1017J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1017J1Keys erdos1011PriceS10A5L7Range1017J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1017J1
