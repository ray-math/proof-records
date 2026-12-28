import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range981J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (836 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range981J1Table : List Erdos1011PriceWitness := [
  ⟨981, 836, 4, 8, 96⟩,
  ⟨981, 848, 4, 8, 98⟩,
  ⟨981, 852, 4, 8, 100⟩,
  ⟨981, 896, 2, 10, 78⟩,
  ⟨981, 897, 2, 10, 78⟩,
  ⟨981, 900, 2, 10, 84⟩,
  ⟨981, 901, 0, 10, 82⟩,
  ⟨981, 912, 2, 10, 84⟩,
  ⟨981, 913, 0, 10, 76⟩,
  ⟨981, 916, 0, 10, 82⟩,
  ⟨981, 960, 2, 10, 78⟩,
  ⟨981, 964, 0, 10, 76⟩,
  ⟨981, 976, 0, 10, 82⟩]

theorem erdos1011PriceS10A5L7Range981J1Keys : erdos1011PriceS10A5L7Range981J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range981J1Domain 981 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range981J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range981J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range981J1 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 836 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range981J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range981J1Keys erdos1011PriceS10A5L7Range981J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range981J1
