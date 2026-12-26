import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range639J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (613 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range639J1Table : List Erdos1011PriceWitness := [
  ⟨639, 613, 3, 10, 114⟩,
  ⟨639, 616, 4, 10, 112⟩,
  ⟨639, 617, 3, 10, 114⟩,
  ⟨639, 618, 3, 10, 114⟩,
  ⟨639, 624, 4, 10, 112⟩,
  ⟨639, 626, 3, 10, 114⟩,
  ⟨639, 628, 3, 10, 114⟩]

theorem erdos1011PriceS10A5L5Range639J1Keys : erdos1011PriceS10A5L5Range639J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range639J1Domain 639 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range639J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range639J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range639J1 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 640) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 613 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range639J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range639J1Keys erdos1011PriceS10A5L5Range639J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range639J1
