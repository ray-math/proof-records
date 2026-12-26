import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1011J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (784 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1011J1Table : List Erdos1011PriceWitness := [
  ⟨1011, 784, 3, 7, 76⟩,
  ⟨1011, 785, 3, 8, 89⟩,
  ⟨1011, 786, 3, 7, 87⟩,
  ⟨1011, 800, 3, 7, 76⟩,
  ⟨1011, 801, 3, 8, 90⟩,
  ⟨1011, 802, 3, 8, 89⟩,
  ⟨1011, 832, 3, 7, 76⟩,
  ⟨1011, 834, 3, 8, 89⟩,
  ⟨1011, 848, 3, 8, 89⟩,
  ⟨1011, 850, 3, 8, 97⟩,
  ⟨1011, 896, 3, 7, 76⟩,
  ⟨1011, 897, 2, 8, 86⟩,
  ⟨1011, 898, 2, 8, 88⟩,
  ⟨1011, 912, 2, 8, 88⟩,
  ⟨1011, 913, 2, 10, 94⟩,
  ⟨1011, 914, 2, 8, 92⟩,
  ⟨1011, 928, 2, 8, 86⟩,
  ⟨1011, 929, 2, 10, 92⟩,
  ⟨1011, 930, 2, 10, 94⟩,
  ⟨1011, 960, 2, 8, 88⟩,
  ⟨1011, 962, 2, 10, 96⟩,
  ⟨1011, 976, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range1011J1Keys : erdos1011PriceS10A5L7Range1011J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1011J1Domain 1011 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1011J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1011J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1011J1 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 784 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1011J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1011J1Keys erdos1011PriceS10A5L7Range1011J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1011J1
