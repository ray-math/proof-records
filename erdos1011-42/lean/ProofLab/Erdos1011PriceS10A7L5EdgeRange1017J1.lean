import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1017J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1017J1Table : List Erdos1011PriceWitness := [
  ⟨1017, 513, 3, 5, 58⟩,
  ⟨1017, 520, 3, 5, 58⟩,
  ⟨1017, 521, 3, 5, 73⟩,
  ⟨1017, 528, 3, 5, 58⟩,
  ⟨1017, 544, 3, 5, 58⟩,
  ⟨1017, 545, 3, 7, 76⟩,
  ⟨1017, 552, 3, 7, 76⟩,
  ⟨1017, 553, 3, 7, 87⟩,
  ⟨1017, 560, 3, 7, 76⟩,
  ⟨1017, 576, 3, 5, 58⟩,
  ⟨1017, 577, 3, 7, 76⟩,
  ⟨1017, 584, 3, 7, 76⟩,
  ⟨1017, 585, 3, 7, 87⟩,
  ⟨1017, 592, 3, 7, 76⟩,
  ⟨1017, 608, 3, 7, 76⟩,
  ⟨1017, 609, 3, 8, 91⟩,
  ⟨1017, 616, 3, 8, 91⟩,
  ⟨1017, 617, 3, 9, 99⟩,
  ⟨1017, 624, 3, 9, 92⟩,
  ⟨1017, 640, 3, 5, 58⟩,
  ⟨1017, 641, 3, 7, 76⟩,
  ⟨1017, 648, 3, 7, 76⟩,
  ⟨1017, 649, 3, 7, 87⟩,
  ⟨1017, 656, 3, 7, 76⟩,
  ⟨1017, 672, 3, 7, 76⟩,
  ⟨1017, 673, 3, 8, 91⟩,
  ⟨1017, 680, 3, 8, 91⟩,
  ⟨1017, 681, 3, 9, 99⟩,
  ⟨1017, 688, 3, 9, 92⟩,
  ⟨1017, 704, 3, 7, 76⟩,
  ⟨1017, 705, 3, 8, 91⟩,
  ⟨1017, 712, 3, 8, 91⟩,
  ⟨1017, 713, 3, 9, 99⟩,
  ⟨1017, 720, 3, 9, 92⟩,
  ⟨1017, 736, 2, 10, 92⟩,
  ⟨1017, 737, 2, 10, 100⟩,
  ⟨1017, 744, 2, 10, 100⟩,
  ⟨1017, 745, 2, 10, 108⟩,
  ⟨1017, 752, 2, 10, 100⟩,
  ⟨1017, 768, 3, 5, 58⟩,
  ⟨1017, 769, 3, 7, 76⟩,
  ⟨1017, 776, 3, 7, 76⟩,
  ⟨1017, 777, 3, 7, 87⟩,
  ⟨1017, 784, 3, 7, 76⟩,
  ⟨1017, 800, 3, 7, 76⟩,
  ⟨1017, 801, 3, 8, 91⟩,
  ⟨1017, 808, 3, 8, 91⟩,
  ⟨1017, 809, 3, 9, 99⟩,
  ⟨1017, 816, 3, 9, 92⟩,
  ⟨1017, 832, 3, 7, 76⟩,
  ⟨1017, 833, 3, 8, 91⟩,
  ⟨1017, 840, 3, 8, 91⟩,
  ⟨1017, 841, 3, 9, 99⟩,
  ⟨1017, 848, 3, 9, 92⟩,
  ⟨1017, 864, 2, 10, 92⟩,
  ⟨1017, 865, 2, 10, 100⟩,
  ⟨1017, 872, 2, 10, 100⟩,
  ⟨1017, 873, 2, 10, 108⟩,
  ⟨1017, 880, 2, 10, 100⟩,
  ⟨1017, 896, 3, 7, 76⟩,
  ⟨1017, 897, 3, 8, 91⟩,
  ⟨1017, 904, 3, 8, 91⟩,
  ⟨1017, 905, 3, 9, 99⟩,
  ⟨1017, 912, 3, 9, 92⟩,
  ⟨1017, 928, 2, 10, 92⟩,
  ⟨1017, 929, 2, 10, 100⟩,
  ⟨1017, 936, 2, 10, 100⟩,
  ⟨1017, 937, 2, 10, 108⟩,
  ⟨1017, 944, 2, 10, 100⟩,
  ⟨1017, 960, 2, 10, 92⟩,
  ⟨1017, 961, 2, 10, 100⟩,
  ⟨1017, 968, 2, 10, 100⟩,
  ⟨1017, 969, 2, 10, 108⟩,
  ⟨1017, 976, 2, 10, 100⟩,
  ⟨1017, 992, 0, 12, 96⟩,
  ⟨1017, 993, 0, 12, 98⟩,
  ⟨1017, 1000, 0, 12, 98⟩,
  ⟨1017, 1001, 0, 12, 104⟩,
  ⟨1017, 1008, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange1017J1Keys : erdos1011PriceS10A7L5EdgeRange1017J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1017J1Domain 1017 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1017J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1017J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1017J1 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1017J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1017J1Keys erdos1011PriceS10A7L5EdgeRange1017J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1017J1
