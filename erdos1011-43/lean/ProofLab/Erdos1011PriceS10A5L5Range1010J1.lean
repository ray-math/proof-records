import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1010J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1010J1Table : List Erdos1011PriceWitness := [
  ⟨1010, 656, 4, 6, 84⟩,
  ⟨1010, 658, 4, 8, 92⟩,
  ⟨1010, 672, 4, 8, 84⟩,
  ⟨1010, 674, 4, 8, 94⟩,
  ⟨1010, 688, 4, 8, 94⟩,
  ⟨1010, 690, 4, 8, 98⟩,
  ⟨1010, 704, 4, 8, 84⟩,
  ⟨1010, 706, 4, 8, 94⟩,
  ⟨1010, 720, 4, 8, 94⟩,
  ⟨1010, 722, 4, 8, 98⟩,
  ⟨1010, 736, 2, 10, 86⟩,
  ⟨1010, 738, 2, 10, 88⟩,
  ⟨1010, 752, 2, 10, 88⟩,
  ⟨1010, 768, 4, 6, 68⟩,
  ⟨1010, 770, 4, 6, 84⟩,
  ⟨1010, 784, 4, 6, 84⟩,
  ⟨1010, 786, 4, 8, 92⟩,
  ⟨1010, 800, 4, 8, 84⟩,
  ⟨1010, 802, 4, 8, 94⟩,
  ⟨1010, 816, 4, 8, 94⟩,
  ⟨1010, 818, 4, 8, 98⟩,
  ⟨1010, 832, 4, 8, 84⟩,
  ⟨1010, 834, 4, 8, 94⟩,
  ⟨1010, 848, 4, 8, 94⟩,
  ⟨1010, 850, 4, 8, 98⟩,
  ⟨1010, 864, 2, 10, 86⟩,
  ⟨1010, 866, 2, 10, 88⟩,
  ⟨1010, 880, 2, 10, 88⟩,
  ⟨1010, 896, 4, 8, 84⟩,
  ⟨1010, 898, 4, 8, 94⟩,
  ⟨1010, 912, 4, 8, 94⟩,
  ⟨1010, 914, 4, 8, 98⟩,
  ⟨1010, 928, 2, 10, 86⟩,
  ⟨1010, 930, 2, 10, 88⟩,
  ⟨1010, 944, 2, 10, 88⟩,
  ⟨1010, 960, 2, 10, 86⟩,
  ⟨1010, 962, 2, 10, 88⟩,
  ⟨1010, 976, 2, 10, 88⟩,
  ⟨1010, 992, 0, 10, 66⟩]

theorem erdos1011PriceS10A5L5Range1010J1Keys : erdos1011PriceS10A5L5Range1010J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1010J1Domain 1010 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1010J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1010J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1010J1 {R J : Nat}
    (hR : 1010 ≤ R ∧ R < 1011) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1010J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1010J1Keys erdos1011PriceS10A5L5Range1010J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1010J1
