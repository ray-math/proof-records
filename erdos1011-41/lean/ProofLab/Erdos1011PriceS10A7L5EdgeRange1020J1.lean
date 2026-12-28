import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1020J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (516 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1020J1Table : List Erdos1011PriceWitness := [
  ⟨1020, 516, 3, 5, 58⟩,
  ⟨1020, 520, 3, 5, 58⟩,
  ⟨1020, 528, 3, 5, 58⟩,
  ⟨1020, 532, 3, 5, 73⟩,
  ⟨1020, 544, 3, 5, 58⟩,
  ⟨1020, 548, 3, 7, 76⟩,
  ⟨1020, 552, 3, 7, 76⟩,
  ⟨1020, 560, 3, 7, 76⟩,
  ⟨1020, 564, 3, 7, 87⟩,
  ⟨1020, 576, 3, 5, 58⟩,
  ⟨1020, 580, 3, 7, 76⟩,
  ⟨1020, 584, 3, 7, 76⟩,
  ⟨1020, 592, 3, 7, 76⟩,
  ⟨1020, 596, 3, 7, 87⟩,
  ⟨1020, 608, 3, 7, 76⟩,
  ⟨1020, 612, 3, 8, 91⟩,
  ⟨1020, 616, 3, 9, 92⟩,
  ⟨1020, 624, 3, 8, 91⟩,
  ⟨1020, 628, 3, 9, 99⟩,
  ⟨1020, 640, 3, 5, 58⟩,
  ⟨1020, 644, 3, 7, 76⟩,
  ⟨1020, 648, 3, 7, 76⟩,
  ⟨1020, 656, 3, 7, 76⟩,
  ⟨1020, 660, 3, 7, 87⟩,
  ⟨1020, 672, 3, 7, 76⟩,
  ⟨1020, 676, 3, 8, 91⟩,
  ⟨1020, 680, 3, 9, 92⟩,
  ⟨1020, 688, 3, 8, 91⟩,
  ⟨1020, 692, 3, 9, 99⟩,
  ⟨1020, 704, 3, 7, 76⟩,
  ⟨1020, 708, 3, 8, 91⟩,
  ⟨1020, 712, 3, 9, 92⟩,
  ⟨1020, 720, 3, 8, 91⟩,
  ⟨1020, 724, 3, 9, 99⟩,
  ⟨1020, 736, 2, 10, 92⟩,
  ⟨1020, 740, 2, 10, 100⟩,
  ⟨1020, 744, 2, 10, 100⟩,
  ⟨1020, 752, 2, 10, 100⟩,
  ⟨1020, 756, 2, 10, 108⟩,
  ⟨1020, 768, 3, 5, 58⟩,
  ⟨1020, 772, 3, 7, 76⟩,
  ⟨1020, 776, 3, 7, 76⟩,
  ⟨1020, 784, 3, 7, 76⟩,
  ⟨1020, 788, 3, 7, 87⟩,
  ⟨1020, 800, 3, 7, 76⟩,
  ⟨1020, 804, 3, 8, 91⟩,
  ⟨1020, 808, 3, 9, 92⟩,
  ⟨1020, 816, 3, 8, 91⟩,
  ⟨1020, 820, 3, 9, 99⟩,
  ⟨1020, 832, 3, 7, 76⟩,
  ⟨1020, 836, 3, 8, 91⟩,
  ⟨1020, 840, 3, 9, 92⟩,
  ⟨1020, 848, 3, 8, 91⟩,
  ⟨1020, 852, 3, 9, 99⟩,
  ⟨1020, 864, 2, 10, 92⟩,
  ⟨1020, 868, 2, 10, 100⟩,
  ⟨1020, 872, 2, 10, 100⟩,
  ⟨1020, 880, 2, 10, 100⟩,
  ⟨1020, 884, 2, 10, 108⟩,
  ⟨1020, 896, 3, 7, 76⟩,
  ⟨1020, 900, 3, 8, 91⟩,
  ⟨1020, 904, 3, 9, 92⟩,
  ⟨1020, 912, 3, 8, 91⟩,
  ⟨1020, 916, 3, 9, 99⟩,
  ⟨1020, 928, 2, 10, 92⟩,
  ⟨1020, 932, 2, 10, 100⟩,
  ⟨1020, 936, 2, 10, 100⟩,
  ⟨1020, 944, 2, 10, 100⟩,
  ⟨1020, 948, 2, 10, 108⟩,
  ⟨1020, 960, 2, 10, 92⟩,
  ⟨1020, 964, 2, 10, 100⟩,
  ⟨1020, 968, 2, 10, 100⟩,
  ⟨1020, 976, 2, 10, 100⟩,
  ⟨1020, 980, 2, 10, 108⟩,
  ⟨1020, 992, 0, 12, 96⟩,
  ⟨1020, 996, 0, 12, 98⟩,
  ⟨1020, 1000, 0, 12, 98⟩,
  ⟨1020, 1008, 0, 12, 98⟩,
  ⟨1020, 1012, 0, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange1020J1Keys : erdos1011PriceS10A7L5EdgeRange1020J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1020J1Domain 1020 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1020J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1020J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1020J1 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 516 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1020J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1020J1Keys erdos1011PriceS10A7L5EdgeRange1020J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1020J1
