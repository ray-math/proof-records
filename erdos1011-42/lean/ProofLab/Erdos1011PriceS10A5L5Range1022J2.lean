import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1022J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (650 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1022J2Table : List Erdos1011PriceWitness := [
  ⟨1022, 650, 3, 7, 94⟩,
  ⟨1022, 656, 3, 5, 76⟩,
  ⟨1022, 658, 3, 6, 94⟩,
  ⟨1022, 660, 3, 7, 94⟩,
  ⟨1022, 672, 3, 7, 80⟩,
  ⟨1022, 674, 2, 8, 94⟩,
  ⟨1022, 676, 2, 8, 88⟩,
  ⟨1022, 680, 2, 8, 88⟩,
  ⟨1022, 682, 2, 8, 98⟩,
  ⟨1022, 688, 2, 8, 94⟩,
  ⟨1022, 690, 2, 8, 104⟩,
  ⟨1022, 692, 2, 8, 98⟩,
  ⟨1022, 704, 3, 7, 80⟩,
  ⟨1022, 706, 2, 8, 94⟩,
  ⟨1022, 708, 2, 8, 88⟩,
  ⟨1022, 712, 2, 8, 88⟩,
  ⟨1022, 714, 2, 8, 98⟩,
  ⟨1022, 720, 2, 8, 94⟩,
  ⟨1022, 722, 2, 8, 104⟩,
  ⟨1022, 724, 2, 8, 98⟩,
  ⟨1022, 736, 2, 8, 84⟩,
  ⟨1022, 738, 2, 8, 94⟩,
  ⟨1022, 740, 2, 10, 96⟩,
  ⟨1022, 744, 2, 10, 96⟩,
  ⟨1022, 752, 2, 8, 94⟩,
  ⟨1022, 768, 3, 5, 58⟩,
  ⟨1022, 770, 3, 5, 76⟩,
  ⟨1022, 772, 3, 7, 80⟩,
  ⟨1022, 776, 3, 7, 80⟩,
  ⟨1022, 778, 3, 7, 94⟩,
  ⟨1022, 784, 3, 5, 76⟩,
  ⟨1022, 786, 3, 6, 94⟩,
  ⟨1022, 788, 3, 7, 94⟩,
  ⟨1022, 800, 3, 7, 80⟩,
  ⟨1022, 802, 2, 8, 94⟩,
  ⟨1022, 804, 2, 8, 88⟩,
  ⟨1022, 808, 2, 8, 88⟩,
  ⟨1022, 810, 2, 8, 98⟩,
  ⟨1022, 816, 2, 8, 94⟩,
  ⟨1022, 818, 2, 8, 104⟩,
  ⟨1022, 820, 2, 8, 98⟩,
  ⟨1022, 832, 3, 7, 80⟩,
  ⟨1022, 834, 2, 8, 94⟩,
  ⟨1022, 836, 2, 8, 88⟩,
  ⟨1022, 840, 2, 8, 88⟩,
  ⟨1022, 842, 2, 8, 98⟩,
  ⟨1022, 848, 2, 8, 94⟩,
  ⟨1022, 850, 2, 8, 104⟩,
  ⟨1022, 852, 2, 8, 98⟩,
  ⟨1022, 864, 2, 8, 84⟩,
  ⟨1022, 866, 2, 8, 94⟩,
  ⟨1022, 868, 2, 10, 96⟩,
  ⟨1022, 872, 2, 10, 96⟩,
  ⟨1022, 880, 2, 8, 94⟩,
  ⟨1022, 896, 3, 7, 80⟩,
  ⟨1022, 898, 2, 8, 94⟩,
  ⟨1022, 900, 2, 8, 88⟩,
  ⟨1022, 904, 2, 8, 88⟩,
  ⟨1022, 906, 2, 8, 98⟩,
  ⟨1022, 912, 2, 8, 94⟩,
  ⟨1022, 914, 2, 8, 104⟩,
  ⟨1022, 916, 2, 8, 98⟩,
  ⟨1022, 928, 2, 8, 84⟩,
  ⟨1022, 930, 2, 8, 94⟩,
  ⟨1022, 932, 2, 10, 96⟩,
  ⟨1022, 936, 2, 10, 96⟩,
  ⟨1022, 944, 2, 8, 94⟩,
  ⟨1022, 960, 2, 8, 84⟩,
  ⟨1022, 962, 2, 8, 94⟩,
  ⟨1022, 964, 2, 10, 96⟩,
  ⟨1022, 968, 2, 10, 96⟩,
  ⟨1022, 976, 2, 8, 94⟩,
  ⟨1022, 992, 0, 10, 78⟩]

theorem erdos1011PriceS10A5L5Range1022J2Keys : erdos1011PriceS10A5L5Range1022J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1022J2Domain 1022 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1022J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1022J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1022J2 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 650 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1022J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1022J2Keys erdos1011PriceS10A5L5Range1022J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1022J2
