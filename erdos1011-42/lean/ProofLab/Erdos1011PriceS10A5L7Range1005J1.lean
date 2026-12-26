import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range1005J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (672 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range1005J1Table : List Erdos1011PriceWitness := [
  ⟨1005, 672, 3, 7, 83⟩,
  ⟨1005, 673, 3, 7, 94⟩,
  ⟨1005, 676, 3, 7, 94⟩,
  ⟨1005, 677, 3, 8, 102⟩,
  ⟨1005, 680, 3, 8, 96⟩,
  ⟨1005, 681, 3, 8, 102⟩,
  ⟨1005, 704, 3, 8, 80⟩,
  ⟨1005, 708, 2, 8, 92⟩,
  ⟨1005, 712, 2, 8, 92⟩,
  ⟨1005, 768, 4, 6, 66⟩,
  ⟨1005, 769, 3, 7, 83⟩,
  ⟨1005, 772, 3, 7, 83⟩,
  ⟨1005, 773, 3, 8, 96⟩,
  ⟨1005, 776, 3, 7, 83⟩,
  ⟨1005, 777, 3, 7, 94⟩,
  ⟨1005, 800, 3, 7, 83⟩,
  ⟨1005, 801, 3, 7, 94⟩,
  ⟨1005, 804, 3, 7, 94⟩,
  ⟨1005, 805, 3, 8, 102⟩,
  ⟨1005, 808, 3, 8, 96⟩,
  ⟨1005, 809, 3, 8, 102⟩,
  ⟨1005, 832, 3, 8, 80⟩,
  ⟨1005, 836, 2, 8, 92⟩,
  ⟨1005, 840, 2, 8, 92⟩,
  ⟨1005, 896, 2, 8, 80⟩,
  ⟨1005, 897, 2, 8, 88⟩,
  ⟨1005, 900, 2, 8, 86⟩,
  ⟨1005, 901, 2, 10, 96⟩,
  ⟨1005, 904, 2, 8, 86⟩,
  ⟨1005, 905, 0, 10, 92⟩,
  ⟨1005, 928, 2, 8, 88⟩,
  ⟨1005, 929, 2, 8, 94⟩,
  ⟨1005, 932, 0, 10, 92⟩,
  ⟨1005, 936, 2, 10, 96⟩,
  ⟨1005, 960, 2, 10, 84⟩,
  ⟨1005, 964, 2, 10, 88⟩,
  ⟨1005, 968, 2, 10, 88⟩]

theorem erdos1011PriceS10A5L7Range1005J1Keys : erdos1011PriceS10A5L7Range1005J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range1005J1Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range1005J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range1005J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range1005J1 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 672 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range1005J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range1005J1Keys erdos1011PriceS10A5L7Range1005J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range1005J1
