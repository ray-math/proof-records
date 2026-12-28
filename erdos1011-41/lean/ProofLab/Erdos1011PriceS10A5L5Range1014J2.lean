import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1014J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (880 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1014J2Table : List Erdos1011PriceWitness := [
  ⟨1014, 880, 2, 10, 96⟩,
  ⟨1014, 896, 3, 8, 85⟩,
  ⟨1014, 898, 3, 8, 97⟩,
  ⟨1014, 900, 3, 8, 97⟩,
  ⟨1014, 912, 3, 8, 96⟩,
  ⟨1014, 914, 3, 8, 104⟩,
  ⟨1014, 916, 3, 8, 104⟩,
  ⟨1014, 928, 2, 10, 88⟩,
  ⟨1014, 930, 2, 10, 92⟩,
  ⟨1014, 932, 2, 10, 92⟩,
  ⟨1014, 944, 2, 10, 96⟩,
  ⟨1014, 960, 2, 10, 88⟩,
  ⟨1014, 962, 2, 10, 92⟩,
  ⟨1014, 964, 2, 10, 92⟩,
  ⟨1014, 976, 2, 10, 96⟩,
  ⟨1014, 992, 0, 10, 72⟩]

theorem erdos1011PriceS10A5L5Range1014J2Keys : erdos1011PriceS10A5L5Range1014J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1014J2Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1014J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1014J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1014J2 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 880 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1014J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1014J2Keys erdos1011PriceS10A5L5Range1014J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1014J2
