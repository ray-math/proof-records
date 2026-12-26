import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1002J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (834 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1002J1Table : List Erdos1011PriceWitness := [
  ⟨1002, 834, 4, 8, 98⟩,
  ⟨1002, 840, 4, 8, 96⟩,
  ⟨1002, 842, 4, 8, 100⟩,
  ⟨1002, 896, 2, 10, 78⟩,
  ⟨1002, 898, 2, 10, 84⟩,
  ⟨1002, 904, 2, 10, 84⟩,
  ⟨1002, 906, 0, 10, 82⟩,
  ⟨1002, 928, 2, 10, 78⟩,
  ⟨1002, 930, 0, 10, 76⟩,
  ⟨1002, 936, 0, 10, 82⟩,
  ⟨1002, 960, 2, 10, 78⟩,
  ⟨1002, 962, 0, 10, 82⟩,
  ⟨1002, 968, 0, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range1002J1Keys : erdos1011PriceS10A5L7Range1002J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1002J1Domain 1002 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1002J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1002J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1002J1 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 834 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1002J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1002J1Keys erdos1011PriceS10A5L7Range1002J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1002J1
