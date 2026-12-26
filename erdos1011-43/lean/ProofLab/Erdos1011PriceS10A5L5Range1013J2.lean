import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1013J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (880 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1013J2Table : List Erdos1011PriceWitness := [
  ⟨1013, 880, 2, 10, 92⟩,
  ⟨1013, 896, 3, 8, 85⟩,
  ⟨1013, 897, 3, 8, 97⟩,
  ⟨1013, 900, 3, 8, 96⟩,
  ⟨1013, 901, 3, 8, 104⟩,
  ⟨1013, 912, 3, 8, 97⟩,
  ⟨1013, 916, 3, 8, 104⟩,
  ⟨1013, 928, 2, 10, 88⟩,
  ⟨1013, 929, 2, 10, 92⟩,
  ⟨1013, 932, 2, 10, 96⟩,
  ⟨1013, 944, 2, 10, 92⟩,
  ⟨1013, 960, 2, 10, 88⟩,
  ⟨1013, 961, 2, 10, 92⟩,
  ⟨1013, 964, 2, 10, 96⟩,
  ⟨1013, 976, 2, 10, 92⟩,
  ⟨1013, 992, 0, 10, 72⟩]

theorem erdos1011PriceS10A5L5Range1013J2Keys : erdos1011PriceS10A5L5Range1013J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1013J2Domain 1013 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1013J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1013J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1013J2 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 880 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1013J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1013J2Keys erdos1011PriceS10A5L5Range1013J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1013J2
