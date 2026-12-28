import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1011J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange1011J1Table : List Erdos1011PriceWitness := [
  ⟨1011, 513, 3, 5, 58⟩,
  ⟨1011, 514, 3, 5, 58⟩,
  ⟨1011, 528, 3, 5, 58⟩,
  ⟨1011, 530, 3, 5, 73⟩,
  ⟨1011, 544, 3, 5, 58⟩,
  ⟨1011, 545, 3, 7, 76⟩,
  ⟨1011, 546, 3, 7, 76⟩,
  ⟨1011, 560, 3, 7, 76⟩,
  ⟨1011, 562, 3, 7, 87⟩,
  ⟨1011, 576, 3, 5, 58⟩,
  ⟨1011, 577, 3, 7, 76⟩,
  ⟨1011, 578, 3, 7, 76⟩,
  ⟨1011, 592, 3, 7, 76⟩,
  ⟨1011, 594, 3, 7, 87⟩,
  ⟨1011, 608, 3, 7, 76⟩,
  ⟨1011, 609, 3, 9, 92⟩,
  ⟨1011, 610, 3, 8, 91⟩,
  ⟨1011, 624, 3, 8, 91⟩,
  ⟨1011, 626, 3, 9, 99⟩,
  ⟨1011, 640, 3, 5, 58⟩,
  ⟨1011, 641, 3, 7, 76⟩,
  ⟨1011, 642, 3, 7, 76⟩,
  ⟨1011, 656, 3, 7, 76⟩,
  ⟨1011, 658, 3, 7, 87⟩,
  ⟨1011, 672, 3, 7, 76⟩,
  ⟨1011, 673, 3, 9, 92⟩,
  ⟨1011, 674, 3, 8, 91⟩,
  ⟨1011, 688, 3, 8, 91⟩,
  ⟨1011, 690, 3, 9, 99⟩,
  ⟨1011, 704, 3, 7, 76⟩,
  ⟨1011, 705, 3, 9, 92⟩,
  ⟨1011, 706, 3, 8, 91⟩,
  ⟨1011, 720, 3, 8, 91⟩,
  ⟨1011, 722, 3, 9, 99⟩,
  ⟨1011, 736, 2, 10, 92⟩,
  ⟨1011, 737, 2, 10, 100⟩,
  ⟨1011, 738, 2, 10, 100⟩,
  ⟨1011, 752, 2, 10, 100⟩,
  ⟨1011, 754, 2, 10, 108⟩,
  ⟨1011, 768, 3, 5, 58⟩,
  ⟨1011, 769, 3, 7, 76⟩,
  ⟨1011, 770, 3, 7, 76⟩,
  ⟨1011, 784, 3, 7, 76⟩,
  ⟨1011, 786, 3, 7, 87⟩,
  ⟨1011, 800, 3, 7, 76⟩,
  ⟨1011, 801, 3, 9, 92⟩,
  ⟨1011, 802, 3, 8, 91⟩,
  ⟨1011, 816, 3, 8, 91⟩,
  ⟨1011, 818, 3, 9, 99⟩,
  ⟨1011, 832, 3, 7, 76⟩,
  ⟨1011, 833, 3, 9, 92⟩,
  ⟨1011, 834, 3, 8, 91⟩,
  ⟨1011, 848, 3, 8, 91⟩,
  ⟨1011, 850, 3, 9, 99⟩,
  ⟨1011, 864, 2, 10, 92⟩,
  ⟨1011, 865, 2, 10, 100⟩,
  ⟨1011, 866, 2, 10, 100⟩,
  ⟨1011, 880, 2, 10, 100⟩,
  ⟨1011, 882, 2, 10, 108⟩,
  ⟨1011, 896, 3, 7, 76⟩,
  ⟨1011, 897, 3, 9, 92⟩,
  ⟨1011, 898, 3, 8, 91⟩,
  ⟨1011, 912, 3, 8, 91⟩,
  ⟨1011, 914, 3, 9, 99⟩,
  ⟨1011, 928, 2, 10, 92⟩,
  ⟨1011, 929, 2, 10, 100⟩,
  ⟨1011, 930, 2, 10, 100⟩,
  ⟨1011, 944, 2, 10, 100⟩,
  ⟨1011, 946, 2, 10, 108⟩,
  ⟨1011, 960, 2, 10, 92⟩,
  ⟨1011, 961, 2, 10, 100⟩,
  ⟨1011, 962, 2, 10, 100⟩,
  ⟨1011, 976, 2, 10, 100⟩,
  ⟨1011, 978, 2, 10, 108⟩,
  ⟨1011, 992, 0, 12, 96⟩,
  ⟨1011, 993, 0, 12, 98⟩,
  ⟨1011, 994, 0, 12, 98⟩,
  ⟨1011, 1008, 0, 12, 98⟩,
  ⟨1011, 1010, 0, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange1011J1Keys : erdos1011PriceS10A7L5EdgeRange1011J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1011J1Domain 1011 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1011J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1011J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1011J1 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1011J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1011J1Keys erdos1011PriceS10A7L5EdgeRange1011J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1011J1
