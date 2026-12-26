import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range766J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (578 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range766J1Table : List Erdos1011PriceWitness := [
  ⟨766, 578, 4, 6, 90⟩,
  ⟨766, 580, 4, 8, 92⟩,
  ⟨766, 584, 4, 8, 92⟩,
  ⟨766, 586, 4, 8, 106⟩,
  ⟨766, 592, 4, 6, 90⟩,
  ⟨766, 594, 4, 8, 106⟩,
  ⟨766, 596, 4, 8, 106⟩,
  ⟨766, 608, 3, 8, 92⟩,
  ⟨766, 610, 3, 8, 104⟩,
  ⟨766, 612, 3, 10, 102⟩,
  ⟨766, 616, 3, 10, 102⟩,
  ⟨766, 618, 3, 10, 108⟩,
  ⟨766, 624, 3, 8, 104⟩,
  ⟨766, 626, 3, 10, 114⟩,
  ⟨766, 628, 3, 10, 108⟩,
  ⟨766, 640, 4, 6, 70⟩,
  ⟨766, 642, 4, 6, 90⟩,
  ⟨766, 644, 4, 8, 92⟩,
  ⟨766, 648, 4, 8, 92⟩,
  ⟨766, 650, 4, 8, 106⟩,
  ⟨766, 656, 4, 6, 90⟩,
  ⟨766, 658, 4, 8, 106⟩,
  ⟨766, 660, 4, 8, 106⟩,
  ⟨766, 672, 3, 8, 92⟩,
  ⟨766, 674, 3, 8, 104⟩,
  ⟨766, 676, 3, 10, 102⟩,
  ⟨766, 680, 3, 10, 102⟩,
  ⟨766, 682, 3, 10, 108⟩,
  ⟨766, 688, 3, 8, 104⟩,
  ⟨766, 690, 3, 10, 114⟩,
  ⟨766, 692, 3, 10, 108⟩,
  ⟨766, 704, 3, 8, 92⟩,
  ⟨766, 706, 3, 8, 104⟩,
  ⟨766, 708, 3, 10, 102⟩,
  ⟨766, 712, 3, 10, 102⟩,
  ⟨766, 714, 3, 10, 108⟩,
  ⟨766, 720, 3, 8, 104⟩,
  ⟨766, 722, 3, 10, 114⟩,
  ⟨766, 724, 3, 10, 108⟩,
  ⟨766, 736, 2, 10, 98⟩,
  ⟨766, 738, 0, 10, 98⟩,
  ⟨766, 740, 2, 10, 96⟩,
  ⟨766, 744, 2, 10, 96⟩,
  ⟨766, 752, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range766J1Keys : erdos1011PriceS10A5L5Range766J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range766J1Domain 766 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range766J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range766J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range766J1 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 578 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range766J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range766J1Keys erdos1011PriceS10A5L5Range766J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range766J1
