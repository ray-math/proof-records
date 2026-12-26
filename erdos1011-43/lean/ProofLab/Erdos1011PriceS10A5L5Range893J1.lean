import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range893J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range893J1Table : List Erdos1011PriceWitness := [
  ⟨893, 577, 4, 6, 90⟩,
  ⟨893, 580, 4, 6, 90⟩,
  ⟨893, 581, 4, 8, 106⟩,
  ⟨893, 584, 4, 8, 92⟩,
  ⟨893, 585, 4, 8, 106⟩,
  ⟨893, 592, 4, 8, 92⟩,
  ⟨893, 596, 4, 8, 106⟩,
  ⟨893, 608, 3, 8, 92⟩,
  ⟨893, 609, 3, 8, 104⟩,
  ⟨893, 612, 3, 8, 104⟩,
  ⟨893, 613, 3, 10, 114⟩,
  ⟨893, 616, 3, 10, 102⟩,
  ⟨893, 617, 3, 10, 108⟩,
  ⟨893, 624, 3, 10, 102⟩,
  ⟨893, 628, 3, 10, 108⟩,
  ⟨893, 768, 4, 6, 70⟩,
  ⟨893, 769, 4, 6, 90⟩,
  ⟨893, 772, 4, 6, 90⟩,
  ⟨893, 773, 4, 8, 106⟩,
  ⟨893, 776, 4, 8, 92⟩,
  ⟨893, 777, 4, 8, 106⟩,
  ⟨893, 784, 4, 8, 92⟩,
  ⟨893, 788, 4, 8, 106⟩,
  ⟨893, 800, 3, 8, 92⟩,
  ⟨893, 801, 3, 8, 104⟩,
  ⟨893, 804, 3, 8, 104⟩,
  ⟨893, 805, 3, 10, 114⟩,
  ⟨893, 808, 3, 10, 102⟩,
  ⟨893, 809, 3, 10, 108⟩,
  ⟨893, 816, 3, 10, 102⟩,
  ⟨893, 820, 3, 10, 108⟩,
  ⟨893, 832, 3, 8, 92⟩,
  ⟨893, 833, 3, 8, 104⟩,
  ⟨893, 836, 3, 8, 104⟩,
  ⟨893, 837, 3, 10, 114⟩,
  ⟨893, 840, 3, 10, 102⟩,
  ⟨893, 841, 3, 10, 108⟩,
  ⟨893, 848, 3, 10, 102⟩,
  ⟨893, 852, 3, 10, 108⟩,
  ⟨893, 864, 2, 10, 98⟩,
  ⟨893, 865, 0, 10, 98⟩,
  ⟨893, 868, 0, 10, 98⟩,
  ⟨893, 872, 2, 10, 96⟩,
  ⟨893, 880, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L5Range893J1Keys : erdos1011PriceS10A5L5Range893J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range893J1Domain 893 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range893J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range893J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range893J1 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range893J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range893J1Keys erdos1011PriceS10A5L5Range893J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range893J1
