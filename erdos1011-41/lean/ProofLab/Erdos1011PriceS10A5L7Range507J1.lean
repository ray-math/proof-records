import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range507J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (458 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range507J1Table : List Erdos1011PriceWitness := [
  ⟨507, 458, 3, 10, 114⟩,
  ⟨507, 464, 3, 10, 102⟩,
  ⟨507, 466, 3, 10, 108⟩]

theorem erdos1011PriceS10A5L7Range507J1Keys : erdos1011PriceS10A5L7Range507J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range507J1Domain 507 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range507J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range507J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range507J1 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 458 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range507J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range507J1Keys erdos1011PriceS10A5L7Range507J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range507J1
