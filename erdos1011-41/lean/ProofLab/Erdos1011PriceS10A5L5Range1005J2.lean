import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1005J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (872 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1005J2Table : List Erdos1011PriceWitness := [
  ⟨1005, 872, 2, 10, 92⟩,
  ⟨1005, 896, 3, 8, 85⟩,
  ⟨1005, 897, 3, 8, 96⟩,
  ⟨1005, 900, 3, 8, 97⟩,
  ⟨1005, 901, 3, 8, 104⟩,
  ⟨1005, 904, 3, 8, 97⟩,
  ⟨1005, 905, 3, 8, 104⟩,
  ⟨1005, 928, 2, 10, 88⟩,
  ⟨1005, 929, 2, 10, 96⟩,
  ⟨1005, 932, 2, 10, 92⟩,
  ⟨1005, 936, 2, 10, 92⟩,
  ⟨1005, 960, 2, 10, 88⟩,
  ⟨1005, 961, 2, 10, 96⟩,
  ⟨1005, 964, 2, 10, 92⟩,
  ⟨1005, 968, 2, 10, 92⟩,
  ⟨1005, 992, 0, 10, 72⟩]

theorem erdos1011PriceS10A5L5Range1005J2Keys : erdos1011PriceS10A5L5Range1005J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1005J2Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1005J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1005J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1005J2 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 872 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1005J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1005J2Keys erdos1011PriceS10A5L5Range1005J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1005J2
