import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange751J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange751J1Table : List Erdos1011PriceWitness := [
  ⟨751, 577, 4, 6, 90⟩,
  ⟨751, 578, 4, 8, 92⟩,
  ⟨751, 580, 4, 8, 92⟩,
  ⟨751, 581, 4, 8, 106⟩,
  ⟨751, 584, 4, 6, 90⟩,
  ⟨751, 585, 4, 8, 106⟩,
  ⟨751, 586, 4, 8, 106⟩,
  ⟨751, 608, 4, 8, 92⟩,
  ⟨751, 609, 3, 9, 106⟩,
  ⟨751, 610, 3, 10, 105⟩,
  ⟨751, 612, 3, 10, 105⟩,
  ⟨751, 613, 3, 10, 114⟩,
  ⟨751, 616, 3, 9, 106⟩,
  ⟨751, 617, 3, 10, 117⟩,
  ⟨751, 618, 3, 10, 114⟩,
  ⟨751, 640, 4, 6, 70⟩,
  ⟨751, 641, 4, 6, 90⟩,
  ⟨751, 642, 4, 8, 92⟩,
  ⟨751, 644, 4, 8, 92⟩,
  ⟨751, 645, 4, 8, 106⟩,
  ⟨751, 648, 4, 6, 90⟩,
  ⟨751, 649, 4, 8, 106⟩,
  ⟨751, 650, 4, 8, 106⟩,
  ⟨751, 672, 4, 8, 92⟩,
  ⟨751, 673, 3, 9, 106⟩,
  ⟨751, 674, 3, 10, 105⟩,
  ⟨751, 676, 3, 10, 105⟩,
  ⟨751, 677, 3, 10, 114⟩,
  ⟨751, 680, 3, 9, 106⟩,
  ⟨751, 681, 3, 10, 117⟩,
  ⟨751, 682, 3, 10, 114⟩,
  ⟨751, 704, 4, 8, 92⟩,
  ⟨751, 705, 3, 9, 106⟩,
  ⟨751, 706, 3, 10, 105⟩,
  ⟨751, 708, 3, 10, 105⟩,
  ⟨751, 709, 3, 10, 114⟩,
  ⟨751, 712, 3, 9, 106⟩,
  ⟨751, 713, 3, 10, 117⟩,
  ⟨751, 714, 3, 10, 114⟩,
  ⟨751, 736, 2, 10, 104⟩,
  ⟨751, 737, 2, 12, 110⟩,
  ⟨751, 738, 2, 12, 108⟩,
  ⟨751, 740, 2, 12, 108⟩,
  ⟨751, 741, 1, 12, 112⟩,
  ⟨751, 744, 2, 12, 110⟩,
  ⟨751, 745, 0, 12, 114⟩,
  ⟨751, 746, 1, 12, 112⟩]

theorem erdos1011PriceS10A7L5EdgeRange751J1Keys : erdos1011PriceS10A7L5EdgeRange751J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange751J1Domain 751 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange751J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange751J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange751J1 {R J : Nat}
    (hR : 751 ≤ R ∧ R < 752) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange751J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange751J1Keys erdos1011PriceS10A7L5EdgeRange751J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange751J1
