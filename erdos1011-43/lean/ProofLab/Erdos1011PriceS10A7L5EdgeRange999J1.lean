import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange999J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange999J1Table : List Erdos1011PriceWitness := [
  ⟨999, 513, 3, 5, 58⟩,
  ⟨999, 514, 3, 5, 58⟩,
  ⟨999, 516, 3, 5, 58⟩,
  ⟨999, 517, 3, 5, 73⟩,
  ⟨999, 544, 3, 5, 58⟩,
  ⟨999, 545, 3, 7, 76⟩,
  ⟨999, 546, 3, 7, 76⟩,
  ⟨999, 548, 3, 7, 76⟩,
  ⟨999, 549, 3, 7, 87⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 577, 3, 7, 76⟩,
  ⟨999, 578, 3, 7, 76⟩,
  ⟨999, 580, 3, 7, 76⟩,
  ⟨999, 581, 3, 7, 87⟩,
  ⟨999, 608, 3, 7, 76⟩,
  ⟨999, 609, 3, 8, 91⟩,
  ⟨999, 610, 3, 9, 92⟩,
  ⟨999, 612, 3, 8, 91⟩,
  ⟨999, 613, 3, 9, 99⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 7, 76⟩,
  ⟨999, 642, 3, 7, 76⟩,
  ⟨999, 644, 3, 7, 76⟩,
  ⟨999, 645, 3, 7, 87⟩,
  ⟨999, 672, 3, 7, 76⟩,
  ⟨999, 673, 3, 8, 91⟩,
  ⟨999, 674, 3, 9, 92⟩,
  ⟨999, 676, 3, 8, 91⟩,
  ⟨999, 677, 3, 9, 99⟩,
  ⟨999, 704, 3, 7, 76⟩,
  ⟨999, 705, 3, 8, 91⟩,
  ⟨999, 706, 3, 9, 92⟩,
  ⟨999, 708, 3, 8, 91⟩,
  ⟨999, 709, 3, 9, 99⟩,
  ⟨999, 736, 2, 10, 92⟩,
  ⟨999, 737, 2, 10, 100⟩,
  ⟨999, 738, 2, 10, 100⟩,
  ⟨999, 740, 2, 10, 100⟩,
  ⟨999, 741, 2, 10, 108⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 769, 3, 7, 76⟩,
  ⟨999, 770, 3, 7, 76⟩,
  ⟨999, 772, 3, 7, 76⟩,
  ⟨999, 773, 3, 7, 87⟩,
  ⟨999, 800, 3, 7, 76⟩,
  ⟨999, 801, 3, 8, 91⟩,
  ⟨999, 802, 3, 9, 92⟩,
  ⟨999, 804, 3, 8, 91⟩,
  ⟨999, 805, 3, 9, 99⟩,
  ⟨999, 832, 3, 7, 76⟩,
  ⟨999, 833, 3, 8, 91⟩,
  ⟨999, 834, 3, 9, 92⟩,
  ⟨999, 836, 3, 8, 91⟩,
  ⟨999, 837, 3, 9, 99⟩,
  ⟨999, 864, 2, 10, 92⟩,
  ⟨999, 865, 2, 10, 100⟩,
  ⟨999, 866, 2, 10, 100⟩,
  ⟨999, 868, 2, 10, 100⟩,
  ⟨999, 869, 2, 10, 108⟩,
  ⟨999, 896, 3, 7, 76⟩,
  ⟨999, 897, 3, 8, 91⟩,
  ⟨999, 898, 3, 9, 92⟩,
  ⟨999, 900, 3, 8, 91⟩,
  ⟨999, 901, 3, 9, 99⟩,
  ⟨999, 928, 2, 10, 92⟩,
  ⟨999, 929, 2, 10, 100⟩,
  ⟨999, 930, 2, 10, 100⟩,
  ⟨999, 932, 2, 10, 100⟩,
  ⟨999, 933, 2, 10, 108⟩,
  ⟨999, 960, 2, 10, 92⟩,
  ⟨999, 961, 2, 10, 100⟩,
  ⟨999, 962, 2, 10, 100⟩,
  ⟨999, 964, 2, 10, 100⟩,
  ⟨999, 965, 2, 10, 108⟩,
  ⟨999, 992, 0, 12, 96⟩,
  ⟨999, 993, 0, 12, 98⟩,
  ⟨999, 994, 0, 12, 98⟩,
  ⟨999, 996, 0, 12, 98⟩,
  ⟨999, 997, 0, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange999J1Keys : erdos1011PriceS10A7L5EdgeRange999J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange999J1Domain 999 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange999J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange999J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange999J1 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange999J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange999J1Keys erdos1011PriceS10A7L5EdgeRange999J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange999J1
