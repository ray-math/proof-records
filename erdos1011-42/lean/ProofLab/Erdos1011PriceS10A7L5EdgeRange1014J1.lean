import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1014J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (432 ≤ J ∧ J < 852))
def erdos1011PriceS10A7L5EdgeRange1014J1Table : List Erdos1011PriceWitness := [
  ⟨1014, 432, 3, 8, 98⟩,
  ⟨1014, 434, 3, 9, 106⟩,
  ⟨1014, 436, 3, 9, 106⟩,
  ⟨1014, 448, 3, 8, 87⟩,
  ⟨1014, 450, 3, 9, 99⟩,
  ⟨1014, 452, 3, 9, 99⟩,
  ⟨1014, 464, 3, 8, 98⟩,
  ⟨1014, 466, 3, 9, 106⟩,
  ⟨1014, 468, 3, 9, 106⟩,
  ⟨1014, 480, 2, 10, 92⟩,
  ⟨1014, 482, 2, 10, 100⟩,
  ⟨1014, 484, 2, 10, 100⟩,
  ⟨1014, 496, 2, 10, 100⟩,
  ⟨1014, 498, 2, 10, 108⟩,
  ⟨1014, 500, 2, 10, 108⟩,
  ⟨1014, 512, 4, 4, 42⟩,
  ⟨1014, 514, 4, 4, 68⟩,
  ⟨1014, 516, 4, 4, 68⟩,
  ⟨1014, 528, 4, 4, 66⟩,
  ⟨1014, 530, 4, 4, 86⟩,
  ⟨1014, 532, 4, 4, 86⟩,
  ⟨1014, 544, 4, 6, 68⟩,
  ⟨1014, 546, 4, 6, 88⟩,
  ⟨1014, 548, 4, 6, 88⟩,
  ⟨1014, 560, 4, 6, 86⟩,
  ⟨1014, 562, 4, 6, 100⟩,
  ⟨1014, 564, 4, 6, 100⟩,
  ⟨1014, 576, 4, 6, 68⟩,
  ⟨1014, 578, 4, 6, 88⟩,
  ⟨1014, 580, 4, 6, 88⟩,
  ⟨1014, 592, 4, 6, 86⟩,
  ⟨1014, 594, 4, 6, 100⟩,
  ⟨1014, 596, 4, 6, 100⟩,
  ⟨1014, 608, 3, 8, 87⟩,
  ⟨1014, 610, 3, 9, 99⟩,
  ⟨1014, 612, 3, 9, 99⟩,
  ⟨1014, 624, 3, 8, 98⟩,
  ⟨1014, 626, 3, 9, 106⟩,
  ⟨1014, 628, 3, 9, 106⟩,
  ⟨1014, 640, 4, 6, 68⟩,
  ⟨1014, 642, 4, 6, 88⟩,
  ⟨1014, 644, 4, 6, 88⟩,
  ⟨1014, 656, 4, 6, 86⟩,
  ⟨1014, 658, 4, 6, 100⟩,
  ⟨1014, 660, 4, 6, 100⟩,
  ⟨1014, 672, 3, 8, 87⟩,
  ⟨1014, 674, 3, 9, 99⟩,
  ⟨1014, 676, 3, 9, 99⟩,
  ⟨1014, 688, 3, 8, 98⟩,
  ⟨1014, 690, 3, 9, 106⟩,
  ⟨1014, 692, 3, 9, 106⟩,
  ⟨1014, 704, 3, 8, 87⟩,
  ⟨1014, 706, 3, 9, 99⟩,
  ⟨1014, 708, 3, 9, 99⟩,
  ⟨1014, 720, 3, 8, 98⟩,
  ⟨1014, 722, 3, 9, 106⟩,
  ⟨1014, 724, 3, 9, 106⟩,
  ⟨1014, 736, 2, 10, 92⟩,
  ⟨1014, 738, 2, 10, 100⟩,
  ⟨1014, 740, 2, 10, 100⟩,
  ⟨1014, 752, 2, 10, 100⟩,
  ⟨1014, 754, 2, 10, 108⟩,
  ⟨1014, 756, 2, 10, 108⟩,
  ⟨1014, 768, 4, 6, 68⟩,
  ⟨1014, 770, 4, 6, 88⟩,
  ⟨1014, 772, 4, 6, 88⟩,
  ⟨1014, 784, 4, 6, 86⟩,
  ⟨1014, 786, 4, 6, 100⟩,
  ⟨1014, 788, 4, 6, 100⟩,
  ⟨1014, 800, 3, 8, 87⟩,
  ⟨1014, 802, 3, 9, 99⟩,
  ⟨1014, 804, 3, 9, 99⟩,
  ⟨1014, 816, 3, 8, 98⟩,
  ⟨1014, 818, 3, 9, 106⟩,
  ⟨1014, 820, 3, 9, 106⟩,
  ⟨1014, 832, 3, 8, 87⟩,
  ⟨1014, 834, 3, 9, 99⟩,
  ⟨1014, 836, 3, 9, 99⟩,
  ⟨1014, 848, 3, 8, 98⟩,
  ⟨1014, 850, 3, 9, 106⟩]

theorem erdos1011PriceS10A7L5EdgeRange1014J1Keys : erdos1011PriceS10A7L5EdgeRange1014J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1014J1Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1014J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1014J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1014J1 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 432 ≤ J ∧ J < 852)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1014J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1014J1Keys erdos1011PriceS10A7L5EdgeRange1014J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1014J1
