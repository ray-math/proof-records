import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range765J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range765J1Table : List Erdos1011PriceWitness := [
  ⟨765, 577, 4, 6, 90⟩,
  ⟨765, 580, 4, 6, 90⟩,
  ⟨765, 581, 4, 8, 106⟩,
  ⟨765, 584, 4, 8, 92⟩,
  ⟨765, 585, 4, 8, 106⟩,
  ⟨765, 592, 4, 8, 92⟩,
  ⟨765, 596, 4, 8, 106⟩,
  ⟨765, 608, 3, 8, 92⟩,
  ⟨765, 609, 3, 8, 104⟩,
  ⟨765, 612, 3, 8, 104⟩,
  ⟨765, 613, 3, 10, 114⟩,
  ⟨765, 616, 3, 10, 102⟩,
  ⟨765, 617, 3, 10, 108⟩,
  ⟨765, 624, 3, 10, 102⟩,
  ⟨765, 628, 3, 10, 108⟩,
  ⟨765, 640, 4, 6, 70⟩,
  ⟨765, 641, 4, 6, 90⟩,
  ⟨765, 644, 4, 6, 90⟩,
  ⟨765, 645, 4, 8, 106⟩,
  ⟨765, 648, 4, 8, 92⟩,
  ⟨765, 649, 4, 8, 106⟩,
  ⟨765, 656, 4, 8, 92⟩,
  ⟨765, 660, 4, 8, 106⟩,
  ⟨765, 672, 3, 8, 92⟩,
  ⟨765, 673, 3, 8, 104⟩,
  ⟨765, 676, 3, 8, 104⟩,
  ⟨765, 677, 3, 10, 114⟩,
  ⟨765, 680, 3, 10, 102⟩,
  ⟨765, 681, 3, 10, 108⟩,
  ⟨765, 688, 3, 10, 102⟩,
  ⟨765, 692, 3, 10, 108⟩,
  ⟨765, 704, 3, 8, 92⟩,
  ⟨765, 705, 3, 8, 104⟩,
  ⟨765, 708, 3, 8, 104⟩,
  ⟨765, 709, 3, 10, 114⟩,
  ⟨765, 712, 3, 10, 102⟩,
  ⟨765, 713, 3, 10, 108⟩,
  ⟨765, 720, 3, 10, 102⟩,
  ⟨765, 724, 3, 10, 108⟩,
  ⟨765, 736, 2, 10, 98⟩,
  ⟨765, 737, 0, 10, 98⟩,
  ⟨765, 740, 0, 10, 98⟩,
  ⟨765, 744, 2, 10, 96⟩,
  ⟨765, 752, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L5Range765J1Keys : erdos1011PriceS10A5L5Range765J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range765J1Domain 765 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range765J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range765J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range765J1 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range765J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range765J1Keys erdos1011PriceS10A5L5Range765J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range765J1
