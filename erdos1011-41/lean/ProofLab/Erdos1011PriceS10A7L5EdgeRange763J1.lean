import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange763J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange763J1Table : List Erdos1011PriceWitness := [
  ⟨763, 577, 4, 8, 92⟩,
  ⟨763, 578, 4, 6, 90⟩,
  ⟨763, 584, 4, 6, 90⟩,
  ⟨763, 585, 4, 8, 106⟩,
  ⟨763, 586, 4, 8, 106⟩,
  ⟨763, 592, 4, 8, 92⟩,
  ⟨763, 594, 4, 8, 106⟩,
  ⟨763, 608, 4, 8, 92⟩,
  ⟨763, 609, 3, 10, 105⟩,
  ⟨763, 610, 3, 9, 106⟩,
  ⟨763, 616, 3, 9, 106⟩,
  ⟨763, 617, 3, 10, 114⟩,
  ⟨763, 618, 3, 10, 117⟩,
  ⟨763, 624, 3, 10, 105⟩,
  ⟨763, 626, 3, 10, 114⟩,
  ⟨763, 640, 4, 6, 70⟩,
  ⟨763, 641, 4, 8, 92⟩,
  ⟨763, 642, 4, 6, 90⟩,
  ⟨763, 648, 4, 6, 90⟩,
  ⟨763, 649, 4, 8, 106⟩,
  ⟨763, 650, 4, 8, 106⟩,
  ⟨763, 656, 4, 8, 92⟩,
  ⟨763, 658, 4, 8, 106⟩,
  ⟨763, 672, 4, 8, 92⟩,
  ⟨763, 673, 3, 10, 105⟩,
  ⟨763, 674, 3, 9, 106⟩,
  ⟨763, 680, 3, 9, 106⟩,
  ⟨763, 681, 3, 10, 114⟩,
  ⟨763, 682, 3, 10, 117⟩,
  ⟨763, 688, 3, 10, 105⟩,
  ⟨763, 690, 3, 10, 114⟩,
  ⟨763, 704, 4, 8, 92⟩,
  ⟨763, 705, 3, 10, 105⟩,
  ⟨763, 706, 3, 9, 106⟩,
  ⟨763, 712, 3, 9, 106⟩,
  ⟨763, 713, 3, 10, 114⟩,
  ⟨763, 714, 3, 10, 117⟩,
  ⟨763, 720, 3, 10, 105⟩,
  ⟨763, 722, 3, 10, 114⟩,
  ⟨763, 736, 2, 10, 104⟩,
  ⟨763, 737, 2, 12, 108⟩,
  ⟨763, 738, 2, 12, 110⟩,
  ⟨763, 744, 2, 12, 110⟩,
  ⟨763, 745, 1, 12, 112⟩,
  ⟨763, 746, 0, 12, 114⟩,
  ⟨763, 752, 2, 12, 108⟩,
  ⟨763, 754, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange763J1Keys : erdos1011PriceS10A7L5EdgeRange763J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange763J1Domain 763 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange763J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange763J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange763J1 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange763J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange763J1Keys erdos1011PriceS10A7L5EdgeRange763J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange763J1
