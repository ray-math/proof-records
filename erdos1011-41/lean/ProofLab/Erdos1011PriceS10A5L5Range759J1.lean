import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range759J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range759J1Table : List Erdos1011PriceWitness := [
  ⟨759, 577, 4, 8, 92⟩,
  ⟨759, 578, 4, 8, 92⟩,
  ⟨759, 580, 4, 6, 90⟩,
  ⟨759, 581, 4, 8, 106⟩,
  ⟨759, 592, 4, 6, 90⟩,
  ⟨759, 594, 4, 8, 106⟩,
  ⟨759, 596, 4, 8, 106⟩,
  ⟨759, 608, 3, 8, 92⟩,
  ⟨759, 609, 3, 10, 102⟩,
  ⟨759, 610, 3, 10, 102⟩,
  ⟨759, 612, 3, 8, 104⟩,
  ⟨759, 613, 3, 10, 108⟩,
  ⟨759, 624, 3, 8, 104⟩,
  ⟨759, 626, 3, 10, 108⟩,
  ⟨759, 628, 3, 10, 114⟩,
  ⟨759, 640, 4, 6, 70⟩,
  ⟨759, 641, 4, 8, 92⟩,
  ⟨759, 642, 4, 8, 92⟩,
  ⟨759, 644, 4, 6, 90⟩,
  ⟨759, 645, 4, 8, 106⟩,
  ⟨759, 656, 4, 6, 90⟩,
  ⟨759, 658, 4, 8, 106⟩,
  ⟨759, 660, 4, 8, 106⟩,
  ⟨759, 672, 3, 8, 92⟩,
  ⟨759, 673, 3, 10, 102⟩,
  ⟨759, 674, 3, 10, 102⟩,
  ⟨759, 676, 3, 8, 104⟩,
  ⟨759, 677, 3, 10, 108⟩,
  ⟨759, 688, 3, 8, 104⟩,
  ⟨759, 690, 3, 10, 108⟩,
  ⟨759, 692, 3, 10, 114⟩,
  ⟨759, 704, 3, 8, 92⟩,
  ⟨759, 705, 3, 10, 102⟩,
  ⟨759, 706, 3, 10, 102⟩,
  ⟨759, 708, 3, 8, 104⟩,
  ⟨759, 709, 3, 10, 108⟩,
  ⟨759, 720, 3, 8, 104⟩,
  ⟨759, 722, 3, 10, 108⟩,
  ⟨759, 724, 3, 10, 114⟩,
  ⟨759, 736, 2, 10, 98⟩,
  ⟨759, 737, 2, 10, 96⟩,
  ⟨759, 738, 2, 10, 96⟩,
  ⟨759, 740, 0, 10, 98⟩,
  ⟨759, 752, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range759J1Keys : erdos1011PriceS10A5L5Range759J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range759J1Domain 759 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range759J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range759J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range759J1 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range759J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range759J1Keys erdos1011PriceS10A5L5Range759J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range759J1
