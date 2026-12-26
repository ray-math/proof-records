import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1007J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 961))
def erdos1011PriceS10A7L5EdgeRange1007J2Table : List Erdos1011PriceWitness := [
  ⟨1007, 641, 3, 5, 76⟩,
  ⟨1007, 642, 3, 7, 80⟩,
  ⟨1007, 644, 3, 7, 80⟩,
  ⟨1007, 645, 3, 7, 94⟩,
  ⟨1007, 648, 3, 5, 76⟩,
  ⟨1007, 649, 3, 6, 94⟩,
  ⟨1007, 650, 3, 7, 94⟩,
  ⟨1007, 672, 3, 7, 80⟩,
  ⟨1007, 673, 2, 8, 94⟩,
  ⟨1007, 674, 2, 8, 94⟩,
  ⟨1007, 676, 2, 8, 94⟩,
  ⟨1007, 677, 2, 10, 104⟩,
  ⟨1007, 680, 2, 8, 94⟩,
  ⟨1007, 681, 3, 8, 108⟩,
  ⟨1007, 682, 2, 10, 104⟩,
  ⟨1007, 704, 3, 7, 80⟩,
  ⟨1007, 705, 2, 8, 94⟩,
  ⟨1007, 706, 2, 8, 94⟩,
  ⟨1007, 708, 2, 8, 94⟩,
  ⟨1007, 709, 2, 10, 104⟩,
  ⟨1007, 712, 2, 8, 94⟩,
  ⟨1007, 713, 3, 8, 108⟩,
  ⟨1007, 714, 2, 10, 104⟩,
  ⟨1007, 736, 2, 10, 90⟩,
  ⟨1007, 737, 2, 10, 100⟩,
  ⟨1007, 738, 2, 10, 100⟩,
  ⟨1007, 740, 2, 10, 100⟩,
  ⟨1007, 741, 2, 10, 110⟩,
  ⟨1007, 744, 2, 10, 100⟩,
  ⟨1007, 745, 2, 10, 110⟩,
  ⟨1007, 746, 2, 10, 110⟩,
  ⟨1007, 768, 3, 5, 58⟩,
  ⟨1007, 769, 3, 5, 76⟩,
  ⟨1007, 770, 3, 7, 80⟩,
  ⟨1007, 772, 3, 7, 80⟩,
  ⟨1007, 773, 3, 7, 94⟩,
  ⟨1007, 776, 3, 5, 76⟩,
  ⟨1007, 777, 3, 6, 94⟩,
  ⟨1007, 778, 3, 7, 94⟩,
  ⟨1007, 800, 3, 7, 80⟩,
  ⟨1007, 801, 2, 8, 94⟩,
  ⟨1007, 802, 2, 8, 94⟩,
  ⟨1007, 804, 2, 8, 94⟩,
  ⟨1007, 805, 2, 10, 104⟩,
  ⟨1007, 808, 2, 8, 94⟩,
  ⟨1007, 809, 3, 8, 108⟩,
  ⟨1007, 810, 2, 10, 104⟩,
  ⟨1007, 832, 3, 7, 80⟩,
  ⟨1007, 833, 2, 8, 94⟩,
  ⟨1007, 834, 2, 8, 94⟩,
  ⟨1007, 836, 2, 8, 94⟩,
  ⟨1007, 837, 2, 10, 104⟩,
  ⟨1007, 840, 2, 8, 94⟩,
  ⟨1007, 841, 3, 8, 108⟩,
  ⟨1007, 842, 2, 10, 104⟩,
  ⟨1007, 864, 2, 10, 90⟩,
  ⟨1007, 865, 2, 10, 100⟩,
  ⟨1007, 866, 2, 10, 100⟩,
  ⟨1007, 868, 2, 10, 100⟩,
  ⟨1007, 869, 2, 10, 110⟩,
  ⟨1007, 872, 2, 10, 100⟩,
  ⟨1007, 873, 2, 10, 110⟩,
  ⟨1007, 874, 2, 10, 110⟩,
  ⟨1007, 896, 3, 7, 80⟩,
  ⟨1007, 897, 2, 8, 94⟩,
  ⟨1007, 898, 2, 8, 94⟩,
  ⟨1007, 900, 2, 8, 94⟩,
  ⟨1007, 901, 2, 10, 104⟩,
  ⟨1007, 904, 2, 8, 94⟩,
  ⟨1007, 905, 3, 8, 108⟩,
  ⟨1007, 906, 2, 10, 104⟩,
  ⟨1007, 928, 2, 10, 90⟩,
  ⟨1007, 929, 2, 10, 100⟩,
  ⟨1007, 930, 2, 10, 100⟩,
  ⟨1007, 932, 2, 10, 100⟩,
  ⟨1007, 933, 2, 10, 110⟩,
  ⟨1007, 936, 2, 10, 100⟩,
  ⟨1007, 937, 2, 10, 110⟩,
  ⟨1007, 938, 2, 10, 110⟩,
  ⟨1007, 960, 2, 10, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange1007J2Keys : erdos1011PriceS10A7L5EdgeRange1007J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1007J2Domain 1007 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1007J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1007J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1007J2 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 961)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1007J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1007J2Keys erdos1011PriceS10A7L5EdgeRange1007J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1007J2
