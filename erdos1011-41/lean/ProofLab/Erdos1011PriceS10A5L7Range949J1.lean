import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range949J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (801 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range949J1Table : List Erdos1011PriceWitness := [
  ⟨949, 801, 4, 8, 98⟩,
  ⟨949, 804, 4, 8, 96⟩,
  ⟨949, 805, 4, 8, 100⟩,
  ⟨949, 896, 2, 10, 78⟩,
  ⟨949, 897, 2, 10, 84⟩,
  ⟨949, 900, 2, 10, 84⟩,
  ⟨949, 901, 0, 10, 82⟩,
  ⟨949, 912, 2, 10, 78⟩,
  ⟨949, 913, 0, 10, 76⟩,
  ⟨949, 916, 0, 10, 82⟩,
  ⟨949, 928, 2, 10, 78⟩,
  ⟨949, 929, 0, 10, 82⟩,
  ⟨949, 932, 0, 10, 76⟩]

theorem erdos1011PriceS10A5L7Range949J1Keys : erdos1011PriceS10A5L7Range949J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range949J1Domain 949 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range949J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range949J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range949J1 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 801 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range949J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range949J1Keys erdos1011PriceS10A5L7Range949J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range949J1
