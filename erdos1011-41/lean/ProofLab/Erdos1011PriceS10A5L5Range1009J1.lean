import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1009J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (864 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1009J1Table : List Erdos1011PriceWitness := [
  ⟨1009, 864, 3, 10, 86⟩,
  ⟨1009, 865, 2, 10, 88⟩,
  ⟨1009, 880, 2, 10, 88⟩,
  ⟨1009, 896, 4, 8, 78⟩,
  ⟨1009, 897, 3, 8, 90⟩,
  ⟨1009, 912, 3, 8, 90⟩,
  ⟨1009, 928, 3, 10, 86⟩,
  ⟨1009, 929, 2, 10, 88⟩,
  ⟨1009, 944, 2, 10, 88⟩,
  ⟨1009, 960, 3, 10, 86⟩,
  ⟨1009, 961, 2, 10, 88⟩,
  ⟨1009, 976, 2, 10, 88⟩,
  ⟨1009, 992, 0, 10, 70⟩]

theorem erdos1011PriceS10A5L5Range1009J1Keys : erdos1011PriceS10A5L5Range1009J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1009J1Domain 1009 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1009J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1009J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1009J1 {R J : Nat}
    (hR : 1009 ≤ R ∧ R < 1010) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 864 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1009J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1009J1Keys erdos1011PriceS10A5L5Range1009J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1009J1
