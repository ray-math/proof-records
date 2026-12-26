import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1019J2Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (649 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range1019J2Table : List Erdos1011PriceWitness := [
  ⟨1019, 649, 3, 7, 94⟩,
  ⟨1019, 650, 3, 6, 94⟩,
  ⟨1019, 656, 3, 7, 80⟩,
  ⟨1019, 658, 3, 7, 94⟩,
  ⟨1019, 672, 3, 7, 80⟩,
  ⟨1019, 673, 2, 8, 88⟩,
  ⟨1019, 674, 2, 8, 94⟩,
  ⟨1019, 680, 2, 8, 94⟩,
  ⟨1019, 681, 2, 8, 98⟩,
  ⟨1019, 682, 2, 8, 104⟩,
  ⟨1019, 688, 2, 8, 88⟩,
  ⟨1019, 690, 2, 8, 98⟩,
  ⟨1019, 704, 3, 7, 80⟩,
  ⟨1019, 705, 2, 8, 88⟩,
  ⟨1019, 706, 2, 8, 94⟩,
  ⟨1019, 712, 2, 8, 94⟩,
  ⟨1019, 713, 2, 8, 98⟩,
  ⟨1019, 714, 2, 8, 104⟩,
  ⟨1019, 720, 2, 8, 88⟩,
  ⟨1019, 722, 2, 8, 98⟩,
  ⟨1019, 736, 2, 8, 84⟩,
  ⟨1019, 737, 2, 10, 96⟩,
  ⟨1019, 738, 2, 8, 94⟩,
  ⟨1019, 744, 2, 8, 94⟩,
  ⟨1019, 752, 2, 10, 96⟩,
  ⟨1019, 768, 3, 5, 58⟩,
  ⟨1019, 769, 3, 7, 80⟩,
  ⟨1019, 770, 3, 5, 76⟩,
  ⟨1019, 776, 3, 5, 76⟩,
  ⟨1019, 777, 3, 7, 94⟩,
  ⟨1019, 778, 3, 6, 94⟩,
  ⟨1019, 784, 3, 7, 80⟩,
  ⟨1019, 786, 3, 7, 94⟩,
  ⟨1019, 800, 3, 7, 80⟩,
  ⟨1019, 801, 2, 8, 88⟩,
  ⟨1019, 802, 2, 8, 94⟩,
  ⟨1019, 808, 2, 8, 94⟩,
  ⟨1019, 809, 2, 8, 98⟩,
  ⟨1019, 810, 2, 8, 104⟩,
  ⟨1019, 816, 2, 8, 88⟩,
  ⟨1019, 818, 2, 8, 98⟩,
  ⟨1019, 832, 3, 7, 80⟩,
  ⟨1019, 833, 2, 8, 88⟩,
  ⟨1019, 834, 2, 8, 94⟩,
  ⟨1019, 840, 2, 8, 94⟩,
  ⟨1019, 841, 2, 8, 98⟩,
  ⟨1019, 842, 2, 8, 104⟩,
  ⟨1019, 848, 2, 8, 88⟩,
  ⟨1019, 850, 2, 8, 98⟩,
  ⟨1019, 864, 2, 8, 84⟩,
  ⟨1019, 865, 2, 10, 96⟩,
  ⟨1019, 866, 2, 8, 94⟩,
  ⟨1019, 872, 2, 8, 94⟩,
  ⟨1019, 880, 2, 10, 96⟩,
  ⟨1019, 896, 3, 7, 80⟩,
  ⟨1019, 897, 2, 8, 88⟩,
  ⟨1019, 898, 2, 8, 94⟩,
  ⟨1019, 904, 2, 8, 94⟩,
  ⟨1019, 905, 2, 8, 98⟩,
  ⟨1019, 906, 2, 8, 104⟩,
  ⟨1019, 912, 2, 8, 88⟩,
  ⟨1019, 914, 2, 8, 98⟩,
  ⟨1019, 928, 2, 8, 84⟩,
  ⟨1019, 929, 2, 10, 96⟩,
  ⟨1019, 930, 2, 8, 94⟩,
  ⟨1019, 936, 2, 8, 94⟩,
  ⟨1019, 944, 2, 10, 96⟩,
  ⟨1019, 960, 2, 8, 84⟩,
  ⟨1019, 961, 2, 10, 96⟩,
  ⟨1019, 962, 2, 8, 94⟩,
  ⟨1019, 968, 2, 8, 94⟩,
  ⟨1019, 976, 2, 10, 96⟩,
  ⟨1019, 992, 0, 10, 78⟩]

theorem erdos1011PriceS10A5L5Range1019J2Keys : erdos1011PriceS10A5L5Range1019J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1019J2Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1019J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1019J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1019J2 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 649 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1019J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1019J2Keys erdos1011PriceS10A5L5Range1019J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1019J2
