import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1006J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (514 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1006J1Table : List Erdos1011PriceWitness := [
  ⟨1006, 514, 3, 5, 58⟩,
  ⟨1006, 516, 3, 5, 58⟩,
  ⟨1006, 520, 3, 5, 58⟩,
  ⟨1006, 522, 3, 5, 73⟩,
  ⟨1006, 544, 3, 5, 58⟩,
  ⟨1006, 546, 3, 7, 76⟩,
  ⟨1006, 548, 3, 7, 76⟩,
  ⟨1006, 552, 3, 7, 76⟩,
  ⟨1006, 554, 3, 7, 87⟩,
  ⟨1006, 576, 3, 5, 58⟩,
  ⟨1006, 578, 3, 7, 76⟩,
  ⟨1006, 580, 3, 7, 76⟩,
  ⟨1006, 584, 3, 7, 76⟩,
  ⟨1006, 586, 3, 7, 87⟩,
  ⟨1006, 608, 3, 7, 76⟩,
  ⟨1006, 610, 3, 8, 91⟩,
  ⟨1006, 612, 3, 9, 92⟩,
  ⟨1006, 616, 3, 8, 91⟩,
  ⟨1006, 618, 3, 9, 99⟩,
  ⟨1006, 640, 3, 5, 58⟩,
  ⟨1006, 642, 3, 7, 76⟩,
  ⟨1006, 644, 3, 7, 76⟩,
  ⟨1006, 648, 3, 7, 76⟩,
  ⟨1006, 650, 3, 7, 87⟩,
  ⟨1006, 672, 3, 7, 76⟩,
  ⟨1006, 674, 3, 8, 91⟩,
  ⟨1006, 676, 3, 9, 92⟩,
  ⟨1006, 680, 3, 8, 91⟩,
  ⟨1006, 682, 3, 9, 99⟩,
  ⟨1006, 704, 3, 7, 76⟩,
  ⟨1006, 706, 3, 8, 91⟩,
  ⟨1006, 708, 3, 9, 92⟩,
  ⟨1006, 712, 3, 8, 91⟩,
  ⟨1006, 714, 3, 9, 99⟩,
  ⟨1006, 736, 2, 10, 92⟩,
  ⟨1006, 738, 2, 10, 100⟩,
  ⟨1006, 740, 2, 10, 100⟩,
  ⟨1006, 744, 2, 10, 100⟩,
  ⟨1006, 746, 2, 10, 108⟩,
  ⟨1006, 768, 3, 5, 58⟩,
  ⟨1006, 770, 3, 7, 76⟩,
  ⟨1006, 772, 3, 7, 76⟩,
  ⟨1006, 776, 3, 7, 76⟩,
  ⟨1006, 778, 3, 7, 87⟩,
  ⟨1006, 800, 3, 7, 76⟩,
  ⟨1006, 802, 3, 8, 91⟩,
  ⟨1006, 804, 3, 9, 92⟩,
  ⟨1006, 808, 3, 8, 91⟩,
  ⟨1006, 810, 3, 9, 99⟩,
  ⟨1006, 832, 3, 7, 76⟩,
  ⟨1006, 834, 3, 8, 91⟩,
  ⟨1006, 836, 3, 9, 92⟩,
  ⟨1006, 840, 3, 8, 91⟩,
  ⟨1006, 842, 3, 9, 99⟩,
  ⟨1006, 864, 2, 10, 92⟩,
  ⟨1006, 866, 2, 10, 100⟩,
  ⟨1006, 868, 2, 10, 100⟩,
  ⟨1006, 872, 2, 10, 100⟩,
  ⟨1006, 874, 2, 10, 108⟩,
  ⟨1006, 896, 3, 7, 76⟩,
  ⟨1006, 898, 3, 8, 91⟩,
  ⟨1006, 900, 3, 9, 92⟩,
  ⟨1006, 904, 3, 8, 91⟩,
  ⟨1006, 906, 3, 9, 99⟩,
  ⟨1006, 928, 2, 10, 92⟩,
  ⟨1006, 930, 2, 10, 100⟩,
  ⟨1006, 932, 2, 10, 100⟩,
  ⟨1006, 936, 2, 10, 100⟩,
  ⟨1006, 938, 2, 10, 108⟩,
  ⟨1006, 960, 2, 10, 92⟩,
  ⟨1006, 962, 2, 10, 100⟩,
  ⟨1006, 964, 2, 10, 100⟩,
  ⟨1006, 968, 2, 10, 100⟩,
  ⟨1006, 970, 2, 10, 108⟩,
  ⟨1006, 992, 0, 12, 96⟩,
  ⟨1006, 994, 0, 12, 98⟩,
  ⟨1006, 996, 0, 12, 98⟩,
  ⟨1006, 1000, 0, 12, 98⟩,
  ⟨1006, 1002, 0, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange1006J1Keys : erdos1011PriceS10A7L5EdgeRange1006J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1006J1Domain 1006 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1006J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1006J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1006J1 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 514 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1006J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1006J1Keys erdos1011PriceS10A7L5EdgeRange1006J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1006J1
