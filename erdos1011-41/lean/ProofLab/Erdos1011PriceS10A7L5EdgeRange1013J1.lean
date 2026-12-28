import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1013J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (421 ≤ J ∧ J < 852))
def erdos1011PriceS10A7L5EdgeRange1013J1Table : List Erdos1011PriceWitness := [
  ⟨1013, 421, 3, 9, 106⟩,
  ⟨1013, 432, 3, 9, 99⟩,
  ⟨1013, 436, 3, 9, 106⟩,
  ⟨1013, 448, 3, 8, 87⟩,
  ⟨1013, 449, 3, 9, 99⟩,
  ⟨1013, 452, 3, 8, 98⟩,
  ⟨1013, 453, 3, 9, 106⟩,
  ⟨1013, 464, 3, 9, 99⟩,
  ⟨1013, 468, 3, 9, 106⟩,
  ⟨1013, 480, 2, 10, 92⟩,
  ⟨1013, 481, 2, 10, 100⟩,
  ⟨1013, 484, 2, 10, 100⟩,
  ⟨1013, 485, 2, 10, 108⟩,
  ⟨1013, 496, 2, 10, 100⟩,
  ⟨1013, 500, 2, 10, 108⟩,
  ⟨1013, 512, 4, 4, 42⟩,
  ⟨1013, 513, 4, 4, 68⟩,
  ⟨1013, 516, 4, 4, 66⟩,
  ⟨1013, 517, 4, 4, 86⟩,
  ⟨1013, 528, 4, 4, 68⟩,
  ⟨1013, 532, 4, 4, 86⟩,
  ⟨1013, 544, 4, 6, 68⟩,
  ⟨1013, 545, 4, 6, 88⟩,
  ⟨1013, 548, 4, 6, 86⟩,
  ⟨1013, 549, 4, 6, 100⟩,
  ⟨1013, 560, 4, 6, 88⟩,
  ⟨1013, 564, 4, 6, 100⟩,
  ⟨1013, 576, 4, 6, 68⟩,
  ⟨1013, 577, 4, 6, 88⟩,
  ⟨1013, 580, 4, 6, 86⟩,
  ⟨1013, 581, 4, 6, 100⟩,
  ⟨1013, 592, 4, 6, 88⟩,
  ⟨1013, 596, 4, 6, 100⟩,
  ⟨1013, 608, 3, 8, 87⟩,
  ⟨1013, 609, 3, 9, 99⟩,
  ⟨1013, 612, 3, 8, 98⟩,
  ⟨1013, 613, 3, 9, 106⟩,
  ⟨1013, 624, 3, 9, 99⟩,
  ⟨1013, 628, 3, 9, 106⟩,
  ⟨1013, 640, 4, 6, 68⟩,
  ⟨1013, 641, 4, 6, 88⟩,
  ⟨1013, 644, 4, 6, 86⟩,
  ⟨1013, 645, 4, 6, 100⟩,
  ⟨1013, 656, 4, 6, 88⟩,
  ⟨1013, 660, 4, 6, 100⟩,
  ⟨1013, 672, 3, 8, 87⟩,
  ⟨1013, 673, 3, 9, 99⟩,
  ⟨1013, 676, 3, 8, 98⟩,
  ⟨1013, 677, 3, 9, 106⟩,
  ⟨1013, 688, 3, 9, 99⟩,
  ⟨1013, 692, 3, 9, 106⟩,
  ⟨1013, 704, 3, 8, 87⟩,
  ⟨1013, 705, 3, 9, 99⟩,
  ⟨1013, 708, 3, 8, 98⟩,
  ⟨1013, 709, 3, 9, 106⟩,
  ⟨1013, 720, 3, 9, 99⟩,
  ⟨1013, 724, 3, 9, 106⟩,
  ⟨1013, 736, 2, 10, 92⟩,
  ⟨1013, 737, 2, 10, 100⟩,
  ⟨1013, 740, 2, 10, 100⟩,
  ⟨1013, 741, 2, 10, 108⟩,
  ⟨1013, 752, 2, 10, 100⟩,
  ⟨1013, 756, 2, 10, 108⟩,
  ⟨1013, 768, 4, 6, 68⟩,
  ⟨1013, 769, 4, 6, 88⟩,
  ⟨1013, 772, 4, 6, 86⟩,
  ⟨1013, 773, 4, 6, 100⟩,
  ⟨1013, 784, 4, 6, 88⟩,
  ⟨1013, 788, 4, 6, 100⟩,
  ⟨1013, 800, 3, 8, 87⟩,
  ⟨1013, 801, 3, 9, 99⟩,
  ⟨1013, 804, 3, 8, 98⟩,
  ⟨1013, 805, 3, 9, 106⟩,
  ⟨1013, 816, 3, 9, 99⟩,
  ⟨1013, 820, 3, 9, 106⟩,
  ⟨1013, 832, 3, 8, 87⟩,
  ⟨1013, 833, 3, 9, 99⟩,
  ⟨1013, 836, 3, 8, 98⟩,
  ⟨1013, 837, 3, 9, 106⟩,
  ⟨1013, 848, 3, 9, 99⟩]

theorem erdos1011PriceS10A7L5EdgeRange1013J1Keys : erdos1011PriceS10A7L5EdgeRange1013J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1013J1Domain 1013 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1013J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1013J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 421 ≤ J ∧ J < 852)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1013J1Keys erdos1011PriceS10A7L5EdgeRange1013J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1013J1
