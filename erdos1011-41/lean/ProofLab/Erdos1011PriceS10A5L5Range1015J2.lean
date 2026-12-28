import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1015J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (645 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1015J2Table : List Erdos1011PriceWitness := [
  ⟨1015, 645, 3, 7, 94⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 658, 3, 7, 94⟩,
  ⟨1015, 660, 3, 6, 94⟩,
  ⟨1015, 672, 3, 7, 80⟩,
  ⟨1015, 673, 2, 8, 88⟩,
  ⟨1015, 674, 2, 8, 88⟩,
  ⟨1015, 676, 2, 8, 94⟩,
  ⟨1015, 677, 2, 8, 98⟩,
  ⟨1015, 688, 2, 8, 94⟩,
  ⟨1015, 690, 2, 8, 98⟩,
  ⟨1015, 692, 2, 8, 104⟩,
  ⟨1015, 704, 3, 7, 80⟩,
  ⟨1015, 705, 2, 8, 88⟩,
  ⟨1015, 706, 2, 8, 88⟩,
  ⟨1015, 708, 2, 8, 94⟩,
  ⟨1015, 709, 2, 8, 98⟩,
  ⟨1015, 720, 2, 8, 94⟩,
  ⟨1015, 722, 2, 8, 98⟩,
  ⟨1015, 724, 2, 8, 104⟩,
  ⟨1015, 736, 2, 8, 84⟩,
  ⟨1015, 737, 2, 10, 96⟩,
  ⟨1015, 738, 2, 10, 96⟩,
  ⟨1015, 740, 2, 8, 94⟩,
  ⟨1015, 752, 2, 8, 94⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 769, 3, 7, 80⟩,
  ⟨1015, 770, 3, 7, 80⟩,
  ⟨1015, 772, 3, 5, 76⟩,
  ⟨1015, 773, 3, 7, 94⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 786, 3, 7, 94⟩,
  ⟨1015, 788, 3, 6, 94⟩,
  ⟨1015, 800, 3, 7, 80⟩,
  ⟨1015, 801, 2, 8, 88⟩,
  ⟨1015, 802, 2, 8, 88⟩,
  ⟨1015, 804, 2, 8, 94⟩,
  ⟨1015, 805, 2, 8, 98⟩,
  ⟨1015, 816, 2, 8, 94⟩,
  ⟨1015, 818, 2, 8, 98⟩,
  ⟨1015, 820, 2, 8, 104⟩,
  ⟨1015, 832, 3, 7, 80⟩,
  ⟨1015, 833, 2, 8, 88⟩,
  ⟨1015, 834, 2, 8, 88⟩,
  ⟨1015, 836, 2, 8, 94⟩,
  ⟨1015, 837, 2, 8, 98⟩,
  ⟨1015, 848, 2, 8, 94⟩,
  ⟨1015, 850, 2, 8, 98⟩,
  ⟨1015, 852, 2, 8, 104⟩,
  ⟨1015, 864, 2, 8, 84⟩,
  ⟨1015, 865, 2, 10, 96⟩,
  ⟨1015, 866, 2, 10, 96⟩,
  ⟨1015, 868, 2, 8, 94⟩,
  ⟨1015, 880, 2, 8, 94⟩,
  ⟨1015, 896, 3, 7, 80⟩,
  ⟨1015, 897, 2, 8, 88⟩,
  ⟨1015, 898, 2, 8, 88⟩,
  ⟨1015, 900, 2, 8, 94⟩,
  ⟨1015, 901, 2, 8, 98⟩,
  ⟨1015, 912, 2, 8, 94⟩,
  ⟨1015, 914, 2, 8, 98⟩,
  ⟨1015, 916, 2, 8, 104⟩,
  ⟨1015, 928, 2, 8, 84⟩,
  ⟨1015, 929, 2, 10, 96⟩,
  ⟨1015, 930, 2, 10, 96⟩,
  ⟨1015, 932, 2, 8, 94⟩,
  ⟨1015, 944, 2, 8, 94⟩,
  ⟨1015, 960, 2, 8, 84⟩,
  ⟨1015, 961, 2, 10, 96⟩,
  ⟨1015, 962, 2, 10, 96⟩,
  ⟨1015, 964, 2, 8, 94⟩,
  ⟨1015, 976, 2, 8, 94⟩,
  ⟨1015, 992, 0, 10, 78⟩]

theorem erdos1011PriceS10A5L5Range1015J2Keys : erdos1011PriceS10A5L5Range1015J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1015J2Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1015J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1015J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1015J2 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 645 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1015J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1015J2Keys erdos1011PriceS10A5L5Range1015J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1015J2
