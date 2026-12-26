import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1015J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 961))
def erdos1011PriceS10A7L5EdgeRange1015J2Table : List Erdos1011PriceWitness := [
  ⟨1015, 641, 3, 7, 80⟩,
  ⟨1015, 642, 3, 7, 80⟩,
  ⟨1015, 644, 3, 5, 76⟩,
  ⟨1015, 645, 3, 7, 94⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 658, 3, 7, 94⟩,
  ⟨1015, 660, 3, 6, 94⟩,
  ⟨1015, 672, 3, 7, 80⟩,
  ⟨1015, 673, 2, 8, 94⟩,
  ⟨1015, 674, 2, 8, 94⟩,
  ⟨1015, 676, 2, 8, 94⟩,
  ⟨1015, 677, 2, 10, 104⟩,
  ⟨1015, 688, 2, 8, 94⟩,
  ⟨1015, 690, 2, 10, 104⟩,
  ⟨1015, 692, 3, 8, 108⟩,
  ⟨1015, 704, 3, 7, 80⟩,
  ⟨1015, 705, 2, 8, 94⟩,
  ⟨1015, 706, 2, 8, 94⟩,
  ⟨1015, 708, 2, 8, 94⟩,
  ⟨1015, 709, 2, 10, 104⟩,
  ⟨1015, 720, 2, 8, 94⟩,
  ⟨1015, 722, 2, 10, 104⟩,
  ⟨1015, 724, 3, 8, 108⟩,
  ⟨1015, 736, 2, 10, 90⟩,
  ⟨1015, 737, 2, 10, 100⟩,
  ⟨1015, 738, 2, 10, 100⟩,
  ⟨1015, 740, 2, 10, 100⟩,
  ⟨1015, 741, 2, 10, 110⟩,
  ⟨1015, 752, 2, 10, 100⟩,
  ⟨1015, 754, 2, 10, 110⟩,
  ⟨1015, 756, 2, 10, 110⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 769, 3, 7, 80⟩,
  ⟨1015, 770, 3, 7, 80⟩,
  ⟨1015, 772, 3, 5, 76⟩,
  ⟨1015, 773, 3, 7, 94⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 786, 3, 7, 94⟩,
  ⟨1015, 788, 3, 6, 94⟩,
  ⟨1015, 800, 3, 7, 80⟩,
  ⟨1015, 801, 2, 8, 94⟩,
  ⟨1015, 802, 2, 8, 94⟩,
  ⟨1015, 804, 2, 8, 94⟩,
  ⟨1015, 805, 2, 10, 104⟩,
  ⟨1015, 816, 2, 8, 94⟩,
  ⟨1015, 818, 2, 10, 104⟩,
  ⟨1015, 820, 3, 8, 108⟩,
  ⟨1015, 832, 3, 7, 80⟩,
  ⟨1015, 833, 2, 8, 94⟩,
  ⟨1015, 834, 2, 8, 94⟩,
  ⟨1015, 836, 2, 8, 94⟩,
  ⟨1015, 837, 2, 10, 104⟩,
  ⟨1015, 848, 2, 8, 94⟩,
  ⟨1015, 850, 2, 10, 104⟩,
  ⟨1015, 852, 3, 8, 108⟩,
  ⟨1015, 864, 2, 10, 90⟩,
  ⟨1015, 865, 2, 10, 100⟩,
  ⟨1015, 866, 2, 10, 100⟩,
  ⟨1015, 868, 2, 10, 100⟩,
  ⟨1015, 869, 2, 10, 110⟩,
  ⟨1015, 880, 2, 10, 100⟩,
  ⟨1015, 882, 2, 10, 110⟩,
  ⟨1015, 884, 2, 10, 110⟩,
  ⟨1015, 896, 3, 7, 80⟩,
  ⟨1015, 897, 2, 8, 94⟩,
  ⟨1015, 898, 2, 8, 94⟩,
  ⟨1015, 900, 2, 8, 94⟩,
  ⟨1015, 901, 2, 10, 104⟩,
  ⟨1015, 912, 2, 8, 94⟩,
  ⟨1015, 914, 2, 10, 104⟩,
  ⟨1015, 916, 3, 8, 108⟩,
  ⟨1015, 928, 2, 10, 90⟩,
  ⟨1015, 929, 2, 10, 100⟩,
  ⟨1015, 930, 2, 10, 100⟩,
  ⟨1015, 932, 2, 10, 100⟩,
  ⟨1015, 933, 2, 10, 110⟩,
  ⟨1015, 944, 2, 10, 100⟩,
  ⟨1015, 946, 2, 10, 110⟩,
  ⟨1015, 948, 2, 10, 110⟩,
  ⟨1015, 960, 2, 10, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange1015J2Keys : erdos1011PriceS10A7L5EdgeRange1015J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1015J2Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1015J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1015J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1015J2 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 961)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1015J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1015J2Keys erdos1011PriceS10A7L5EdgeRange1015J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1015J2
