import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range894J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (578 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range894J1Table : List Erdos1011PriceWitness := [
  ⟨894, 578, 4, 6, 90⟩,
  ⟨894, 580, 4, 8, 92⟩,
  ⟨894, 584, 4, 8, 92⟩,
  ⟨894, 586, 4, 8, 106⟩,
  ⟨894, 592, 4, 6, 90⟩,
  ⟨894, 594, 4, 8, 106⟩,
  ⟨894, 596, 4, 8, 106⟩,
  ⟨894, 608, 3, 8, 92⟩,
  ⟨894, 610, 3, 8, 104⟩,
  ⟨894, 612, 3, 10, 102⟩,
  ⟨894, 616, 3, 10, 102⟩,
  ⟨894, 618, 3, 10, 108⟩,
  ⟨894, 624, 3, 8, 104⟩,
  ⟨894, 626, 3, 10, 114⟩,
  ⟨894, 628, 3, 10, 108⟩,
  ⟨894, 768, 4, 6, 70⟩,
  ⟨894, 770, 4, 6, 90⟩,
  ⟨894, 772, 4, 8, 92⟩,
  ⟨894, 776, 4, 8, 92⟩,
  ⟨894, 778, 4, 8, 106⟩,
  ⟨894, 784, 4, 6, 90⟩,
  ⟨894, 786, 4, 8, 106⟩,
  ⟨894, 788, 4, 8, 106⟩,
  ⟨894, 800, 3, 8, 92⟩,
  ⟨894, 802, 3, 8, 104⟩,
  ⟨894, 804, 3, 10, 102⟩,
  ⟨894, 808, 3, 10, 102⟩,
  ⟨894, 810, 3, 10, 108⟩,
  ⟨894, 816, 3, 8, 104⟩,
  ⟨894, 818, 3, 10, 114⟩,
  ⟨894, 820, 3, 10, 108⟩,
  ⟨894, 832, 3, 8, 92⟩,
  ⟨894, 834, 3, 8, 104⟩,
  ⟨894, 836, 3, 10, 102⟩,
  ⟨894, 840, 3, 10, 102⟩,
  ⟨894, 842, 3, 10, 108⟩,
  ⟨894, 848, 3, 8, 104⟩,
  ⟨894, 850, 3, 10, 114⟩,
  ⟨894, 852, 3, 10, 108⟩,
  ⟨894, 864, 2, 10, 98⟩,
  ⟨894, 866, 0, 10, 98⟩,
  ⟨894, 868, 2, 10, 96⟩,
  ⟨894, 872, 2, 10, 96⟩,
  ⟨894, 880, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range894J1Keys : erdos1011PriceS10A5L5Range894J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range894J1Domain 894 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range894J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range894J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range894J1 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 578 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range894J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range894J1Keys erdos1011PriceS10A5L5Range894J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range894J1
