import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1018J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (426 ≤ J ∧ J < 850))
def erdos1011PriceS10A7L5EdgeRange1018J1Table : List Erdos1011PriceWitness := [
  ⟨1018, 426, 3, 9, 106⟩,
  ⟨1018, 432, 3, 9, 99⟩,
  ⟨1018, 434, 3, 9, 106⟩,
  ⟨1018, 448, 3, 8, 87⟩,
  ⟨1018, 450, 3, 8, 98⟩,
  ⟨1018, 456, 3, 9, 99⟩,
  ⟨1018, 458, 3, 9, 106⟩,
  ⟨1018, 464, 3, 9, 99⟩,
  ⟨1018, 466, 3, 9, 106⟩,
  ⟨1018, 480, 2, 10, 92⟩,
  ⟨1018, 482, 2, 10, 100⟩,
  ⟨1018, 488, 2, 10, 100⟩,
  ⟨1018, 490, 2, 10, 108⟩,
  ⟨1018, 496, 2, 10, 100⟩,
  ⟨1018, 498, 2, 10, 108⟩,
  ⟨1018, 512, 4, 4, 42⟩,
  ⟨1018, 514, 4, 4, 66⟩,
  ⟨1018, 520, 4, 4, 68⟩,
  ⟨1018, 522, 4, 4, 86⟩,
  ⟨1018, 528, 4, 4, 68⟩,
  ⟨1018, 530, 4, 4, 86⟩,
  ⟨1018, 544, 4, 6, 68⟩,
  ⟨1018, 546, 4, 6, 86⟩,
  ⟨1018, 552, 4, 6, 88⟩,
  ⟨1018, 554, 4, 6, 100⟩,
  ⟨1018, 560, 4, 6, 88⟩,
  ⟨1018, 562, 4, 6, 100⟩,
  ⟨1018, 576, 4, 6, 68⟩,
  ⟨1018, 578, 4, 6, 86⟩,
  ⟨1018, 584, 4, 6, 88⟩,
  ⟨1018, 586, 4, 6, 100⟩,
  ⟨1018, 592, 4, 6, 88⟩,
  ⟨1018, 594, 4, 6, 100⟩,
  ⟨1018, 608, 3, 8, 87⟩,
  ⟨1018, 610, 3, 8, 98⟩,
  ⟨1018, 616, 3, 9, 99⟩,
  ⟨1018, 618, 3, 9, 106⟩,
  ⟨1018, 624, 3, 9, 99⟩,
  ⟨1018, 626, 3, 9, 106⟩,
  ⟨1018, 640, 4, 6, 68⟩,
  ⟨1018, 642, 4, 6, 86⟩,
  ⟨1018, 648, 4, 6, 88⟩,
  ⟨1018, 650, 4, 6, 100⟩,
  ⟨1018, 656, 4, 6, 88⟩,
  ⟨1018, 658, 4, 6, 100⟩,
  ⟨1018, 672, 3, 8, 87⟩,
  ⟨1018, 674, 3, 8, 98⟩,
  ⟨1018, 680, 3, 9, 99⟩,
  ⟨1018, 682, 3, 9, 106⟩,
  ⟨1018, 688, 3, 9, 99⟩,
  ⟨1018, 690, 3, 9, 106⟩,
  ⟨1018, 704, 3, 8, 87⟩,
  ⟨1018, 706, 3, 8, 98⟩,
  ⟨1018, 712, 3, 9, 99⟩,
  ⟨1018, 714, 3, 9, 106⟩,
  ⟨1018, 720, 3, 9, 99⟩,
  ⟨1018, 722, 3, 9, 106⟩,
  ⟨1018, 736, 2, 10, 92⟩,
  ⟨1018, 738, 2, 10, 100⟩,
  ⟨1018, 744, 2, 10, 100⟩,
  ⟨1018, 746, 2, 10, 108⟩,
  ⟨1018, 752, 2, 10, 100⟩,
  ⟨1018, 754, 2, 10, 108⟩,
  ⟨1018, 768, 4, 6, 68⟩,
  ⟨1018, 770, 4, 6, 86⟩,
  ⟨1018, 776, 4, 6, 88⟩,
  ⟨1018, 778, 4, 6, 100⟩,
  ⟨1018, 784, 4, 6, 88⟩,
  ⟨1018, 786, 4, 6, 100⟩,
  ⟨1018, 800, 3, 8, 87⟩,
  ⟨1018, 802, 3, 8, 98⟩,
  ⟨1018, 808, 3, 9, 99⟩,
  ⟨1018, 810, 3, 9, 106⟩,
  ⟨1018, 816, 3, 9, 99⟩,
  ⟨1018, 818, 3, 9, 106⟩,
  ⟨1018, 832, 3, 8, 87⟩,
  ⟨1018, 834, 3, 8, 98⟩,
  ⟨1018, 840, 3, 9, 99⟩,
  ⟨1018, 842, 3, 9, 106⟩,
  ⟨1018, 848, 3, 9, 99⟩]

theorem erdos1011PriceS10A7L5EdgeRange1018J1Keys : erdos1011PriceS10A7L5EdgeRange1018J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1018J1Domain 1018 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1018J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1018J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1018J1 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 426 ≤ J ∧ J < 850)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1018J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1018J1Keys erdos1011PriceS10A7L5EdgeRange1018J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1018J1
