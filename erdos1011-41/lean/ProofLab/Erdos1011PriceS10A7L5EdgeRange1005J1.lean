import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1005J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (421 ≤ J ∧ J < 841))
def erdos1011PriceS10A7L5EdgeRange1005J1Table : List Erdos1011PriceWitness := [
  ⟨1005, 421, 3, 9, 106⟩,
  ⟨1005, 424, 3, 9, 99⟩,
  ⟨1005, 425, 3, 9, 106⟩,
  ⟨1005, 448, 3, 8, 87⟩,
  ⟨1005, 449, 3, 8, 98⟩,
  ⟨1005, 452, 3, 9, 99⟩,
  ⟨1005, 453, 3, 9, 106⟩,
  ⟨1005, 456, 3, 9, 99⟩,
  ⟨1005, 457, 3, 9, 106⟩,
  ⟨1005, 480, 2, 10, 92⟩,
  ⟨1005, 481, 2, 10, 100⟩,
  ⟨1005, 484, 2, 10, 100⟩,
  ⟨1005, 485, 2, 10, 108⟩,
  ⟨1005, 488, 2, 10, 100⟩,
  ⟨1005, 489, 2, 10, 108⟩,
  ⟨1005, 512, 4, 4, 42⟩,
  ⟨1005, 513, 4, 4, 66⟩,
  ⟨1005, 516, 4, 4, 68⟩,
  ⟨1005, 517, 4, 4, 86⟩,
  ⟨1005, 520, 4, 4, 68⟩,
  ⟨1005, 521, 4, 4, 86⟩,
  ⟨1005, 544, 4, 6, 68⟩,
  ⟨1005, 545, 4, 6, 86⟩,
  ⟨1005, 548, 4, 6, 88⟩,
  ⟨1005, 549, 4, 6, 100⟩,
  ⟨1005, 552, 4, 6, 88⟩,
  ⟨1005, 553, 4, 6, 100⟩,
  ⟨1005, 576, 4, 6, 68⟩,
  ⟨1005, 577, 4, 6, 86⟩,
  ⟨1005, 580, 4, 6, 88⟩,
  ⟨1005, 581, 4, 6, 100⟩,
  ⟨1005, 584, 4, 6, 88⟩,
  ⟨1005, 585, 4, 6, 100⟩,
  ⟨1005, 608, 3, 8, 87⟩,
  ⟨1005, 609, 3, 8, 98⟩,
  ⟨1005, 612, 3, 9, 99⟩,
  ⟨1005, 613, 3, 9, 106⟩,
  ⟨1005, 616, 3, 9, 99⟩,
  ⟨1005, 617, 3, 9, 106⟩,
  ⟨1005, 640, 4, 6, 68⟩,
  ⟨1005, 641, 4, 6, 86⟩,
  ⟨1005, 644, 4, 6, 88⟩,
  ⟨1005, 645, 4, 6, 100⟩,
  ⟨1005, 648, 4, 6, 88⟩,
  ⟨1005, 649, 4, 6, 100⟩,
  ⟨1005, 672, 3, 8, 87⟩,
  ⟨1005, 673, 3, 8, 98⟩,
  ⟨1005, 676, 3, 9, 99⟩,
  ⟨1005, 677, 3, 9, 106⟩,
  ⟨1005, 680, 3, 9, 99⟩,
  ⟨1005, 681, 3, 9, 106⟩,
  ⟨1005, 704, 3, 8, 87⟩,
  ⟨1005, 705, 3, 8, 98⟩,
  ⟨1005, 708, 3, 9, 99⟩,
  ⟨1005, 709, 3, 9, 106⟩,
  ⟨1005, 712, 3, 9, 99⟩,
  ⟨1005, 713, 3, 9, 106⟩,
  ⟨1005, 736, 2, 10, 92⟩,
  ⟨1005, 737, 2, 10, 100⟩,
  ⟨1005, 740, 2, 10, 100⟩,
  ⟨1005, 741, 2, 10, 108⟩,
  ⟨1005, 744, 2, 10, 100⟩,
  ⟨1005, 745, 2, 10, 108⟩,
  ⟨1005, 768, 4, 6, 68⟩,
  ⟨1005, 769, 4, 6, 86⟩,
  ⟨1005, 772, 4, 6, 88⟩,
  ⟨1005, 773, 4, 6, 100⟩,
  ⟨1005, 776, 4, 6, 88⟩,
  ⟨1005, 777, 4, 6, 100⟩,
  ⟨1005, 800, 3, 8, 87⟩,
  ⟨1005, 801, 3, 8, 98⟩,
  ⟨1005, 804, 3, 9, 99⟩,
  ⟨1005, 805, 3, 9, 106⟩,
  ⟨1005, 808, 3, 9, 99⟩,
  ⟨1005, 809, 3, 9, 106⟩,
  ⟨1005, 832, 3, 8, 87⟩,
  ⟨1005, 833, 3, 8, 98⟩,
  ⟨1005, 836, 3, 9, 99⟩,
  ⟨1005, 837, 3, 9, 106⟩,
  ⟨1005, 840, 3, 9, 99⟩]

theorem erdos1011PriceS10A7L5EdgeRange1005J1Keys : erdos1011PriceS10A7L5EdgeRange1005J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1005J1Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1005J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1005J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1005J1 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 421 ≤ J ∧ J < 841)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1005J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1005J1Keys erdos1011PriceS10A7L5EdgeRange1005J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1005J1
