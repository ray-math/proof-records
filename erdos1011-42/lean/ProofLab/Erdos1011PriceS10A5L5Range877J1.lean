import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range877J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (805 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range877J1Table : List Erdos1011PriceWitness := [
  ⟨877, 805, 4, 10, 102⟩,
  ⟨877, 808, 4, 10, 100⟩,
  ⟨877, 809, 4, 10, 102⟩,
  ⟨877, 832, 4, 10, 92⟩,
  ⟨877, 833, 4, 10, 102⟩,
  ⟨877, 836, 4, 10, 100⟩,
  ⟨877, 837, 4, 10, 102⟩,
  ⟨877, 840, 4, 10, 100⟩,
  ⟨877, 841, 4, 10, 102⟩,
  ⟨877, 864, 2, 10, 86⟩,
  ⟨877, 865, 0, 10, 82⟩,
  ⟨877, 868, 0, 10, 82⟩,
  ⟨877, 872, 0, 10, 82⟩]

theorem erdos1011PriceS10A5L5Range877J1Keys : erdos1011PriceS10A5L5Range877J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range877J1Domain 877 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range877J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range877J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range877J1 {R J : Nat}
    (hR : 877 ≤ R ∧ R < 878) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 805 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range877J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range877J1Keys erdos1011PriceS10A5L5Range877J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range877J1
