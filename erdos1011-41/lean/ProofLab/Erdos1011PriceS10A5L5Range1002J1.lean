import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1002J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (648 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1002J1Table : List Erdos1011PriceWitness := [
  ⟨1002, 648, 4, 6, 84⟩,
  ⟨1002, 650, 4, 8, 92⟩,
  ⟨1002, 672, 4, 8, 84⟩,
  ⟨1002, 674, 4, 8, 94⟩,
  ⟨1002, 680, 4, 8, 94⟩,
  ⟨1002, 682, 4, 8, 98⟩,
  ⟨1002, 704, 4, 8, 84⟩,
  ⟨1002, 706, 4, 8, 94⟩,
  ⟨1002, 712, 4, 8, 94⟩,
  ⟨1002, 714, 4, 8, 98⟩,
  ⟨1002, 736, 2, 10, 86⟩,
  ⟨1002, 738, 2, 10, 88⟩,
  ⟨1002, 744, 2, 10, 88⟩,
  ⟨1002, 768, 4, 6, 68⟩,
  ⟨1002, 770, 4, 6, 84⟩,
  ⟨1002, 776, 4, 6, 84⟩,
  ⟨1002, 778, 4, 8, 92⟩,
  ⟨1002, 800, 4, 8, 84⟩,
  ⟨1002, 802, 4, 8, 94⟩,
  ⟨1002, 808, 4, 8, 94⟩,
  ⟨1002, 810, 4, 8, 98⟩,
  ⟨1002, 832, 4, 8, 84⟩,
  ⟨1002, 834, 4, 8, 94⟩,
  ⟨1002, 840, 4, 8, 94⟩,
  ⟨1002, 842, 4, 8, 98⟩,
  ⟨1002, 864, 2, 10, 86⟩,
  ⟨1002, 866, 2, 10, 88⟩,
  ⟨1002, 872, 2, 10, 88⟩,
  ⟨1002, 896, 4, 8, 84⟩,
  ⟨1002, 898, 4, 8, 94⟩,
  ⟨1002, 904, 4, 8, 94⟩,
  ⟨1002, 906, 4, 8, 98⟩,
  ⟨1002, 928, 2, 10, 86⟩,
  ⟨1002, 930, 2, 10, 88⟩,
  ⟨1002, 936, 2, 10, 88⟩,
  ⟨1002, 960, 2, 10, 86⟩,
  ⟨1002, 962, 2, 10, 88⟩,
  ⟨1002, 968, 2, 10, 88⟩,
  ⟨1002, 992, 0, 10, 66⟩]

theorem erdos1011PriceS10A5L5Range1002J1Keys : erdos1011PriceS10A5L5Range1002J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1002J1Domain 1002 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1002J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1002J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1002J1 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 648 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1002J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1002J1Keys erdos1011PriceS10A5L5Range1002J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1002J1
