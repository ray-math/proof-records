import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range958J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (776 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range958J1Table : List Erdos1011PriceWitness := [
  ⟨958, 776, 3, 7, 76⟩,
  ⟨958, 778, 3, 8, 89⟩,
  ⟨958, 784, 3, 7, 76⟩,
  ⟨958, 786, 3, 8, 89⟩,
  ⟨958, 788, 3, 8, 90⟩,
  ⟨958, 800, 3, 7, 76⟩,
  ⟨958, 802, 3, 7, 87⟩,
  ⟨958, 804, 3, 8, 89⟩,
  ⟨958, 808, 3, 8, 89⟩,
  ⟨958, 810, 3, 8, 97⟩,
  ⟨958, 896, 3, 7, 76⟩,
  ⟨958, 898, 2, 8, 88⟩,
  ⟨958, 900, 2, 8, 86⟩,
  ⟨958, 904, 2, 8, 88⟩,
  ⟨958, 906, 2, 10, 96⟩,
  ⟨958, 912, 2, 8, 86⟩,
  ⟨958, 914, 2, 10, 94⟩,
  ⟨958, 916, 2, 10, 92⟩,
  ⟨958, 928, 2, 8, 88⟩,
  ⟨958, 930, 2, 8, 92⟩,
  ⟨958, 932, 2, 10, 94⟩,
  ⟨958, 936, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L7Range958J1Keys : erdos1011PriceS10A5L7Range958J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range958J1Domain 958 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range958J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range958J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range958J1 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 776 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range958J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range958J1Keys erdos1011PriceS10A5L7Range958J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range958J1
