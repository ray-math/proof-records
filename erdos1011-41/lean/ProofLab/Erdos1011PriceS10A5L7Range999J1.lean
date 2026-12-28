import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range999J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (772 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range999J1Table : List Erdos1011PriceWitness := [
  ⟨999, 772, 3, 7, 76⟩,
  ⟨999, 773, 3, 8, 89⟩,
  ⟨999, 800, 3, 7, 76⟩,
  ⟨999, 801, 3, 8, 89⟩,
  ⟨999, 802, 3, 8, 89⟩,
  ⟨999, 804, 3, 7, 87⟩,
  ⟨999, 805, 3, 8, 97⟩,
  ⟨999, 832, 3, 7, 76⟩,
  ⟨999, 834, 3, 8, 90⟩,
  ⟨999, 836, 3, 8, 89⟩,
  ⟨999, 896, 3, 7, 76⟩,
  ⟨999, 897, 2, 8, 88⟩,
  ⟨999, 898, 2, 8, 86⟩,
  ⟨999, 900, 2, 8, 88⟩,
  ⟨999, 901, 2, 10, 96⟩,
  ⟨999, 928, 2, 8, 88⟩,
  ⟨999, 929, 2, 10, 96⟩,
  ⟨999, 930, 2, 10, 94⟩,
  ⟨999, 932, 2, 8, 92⟩,
  ⟨999, 960, 2, 8, 86⟩,
  ⟨999, 962, 2, 10, 92⟩,
  ⟨999, 964, 2, 10, 94⟩]

theorem erdos1011PriceS10A5L7Range999J1Keys : erdos1011PriceS10A5L7Range999J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range999J1Domain 999 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range999J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range999J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range999J1 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 772 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range999J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range999J1Keys erdos1011PriceS10A5L7Range999J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range999J1
