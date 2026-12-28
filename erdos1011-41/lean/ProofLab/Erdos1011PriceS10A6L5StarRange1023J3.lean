import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1023J3Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (692 ≤ J ∧ J < 930))
def erdos1011PriceS10A6L5StarRange1023J3Table : List Erdos1011PriceWitness := [
  ⟨1023, 692, 2, 8, 96⟩,
  ⟨1023, 704, 2, 6, 60⟩,
  ⟨1023, 705, 2, 8, 80⟩,
  ⟨1023, 706, 2, 8, 80⟩,
  ⟨1023, 708, 2, 8, 80⟩,
  ⟨1023, 709, 2, 8, 96⟩,
  ⟨1023, 712, 2, 8, 80⟩,
  ⟨1023, 713, 2, 8, 96⟩,
  ⟨1023, 714, 2, 8, 96⟩,
  ⟨1023, 720, 2, 8, 80⟩,
  ⟨1023, 722, 2, 8, 96⟩,
  ⟨1023, 724, 2, 8, 96⟩,
  ⟨1023, 736, 2, 8, 80⟩,
  ⟨1023, 737, 2, 8, 98⟩,
  ⟨1023, 738, 2, 8, 98⟩,
  ⟨1023, 740, 2, 8, 98⟩,
  ⟨1023, 741, 2, 10, 110⟩,
  ⟨1023, 744, 2, 8, 98⟩,
  ⟨1023, 745, 2, 10, 110⟩,
  ⟨1023, 746, 2, 10, 110⟩,
  ⟨1023, 752, 2, 8, 98⟩,
  ⟨1023, 754, 2, 10, 110⟩,
  ⟨1023, 756, 2, 10, 110⟩,
  ⟨1023, 768, 2, 4, 40⟩,
  ⟨1023, 769, 2, 6, 60⟩,
  ⟨1023, 770, 2, 6, 60⟩,
  ⟨1023, 772, 2, 6, 60⟩,
  ⟨1023, 773, 2, 8, 80⟩,
  ⟨1023, 776, 2, 6, 60⟩,
  ⟨1023, 777, 2, 8, 80⟩,
  ⟨1023, 778, 2, 8, 80⟩,
  ⟨1023, 784, 2, 6, 60⟩,
  ⟨1023, 786, 2, 8, 80⟩,
  ⟨1023, 788, 2, 8, 80⟩,
  ⟨1023, 800, 2, 6, 60⟩,
  ⟨1023, 801, 2, 8, 80⟩,
  ⟨1023, 802, 2, 8, 80⟩,
  ⟨1023, 804, 2, 8, 80⟩,
  ⟨1023, 805, 2, 8, 96⟩,
  ⟨1023, 808, 2, 8, 80⟩,
  ⟨1023, 809, 2, 8, 96⟩,
  ⟨1023, 810, 2, 8, 96⟩,
  ⟨1023, 816, 2, 8, 80⟩,
  ⟨1023, 818, 2, 8, 96⟩,
  ⟨1023, 820, 2, 8, 96⟩,
  ⟨1023, 832, 2, 6, 60⟩,
  ⟨1023, 833, 2, 8, 80⟩,
  ⟨1023, 834, 2, 8, 80⟩,
  ⟨1023, 836, 2, 8, 80⟩,
  ⟨1023, 837, 2, 8, 96⟩,
  ⟨1023, 840, 2, 8, 80⟩,
  ⟨1023, 841, 2, 8, 96⟩,
  ⟨1023, 842, 2, 8, 96⟩,
  ⟨1023, 848, 2, 8, 80⟩,
  ⟨1023, 850, 2, 8, 96⟩,
  ⟨1023, 852, 2, 8, 96⟩,
  ⟨1023, 864, 2, 8, 80⟩,
  ⟨1023, 865, 2, 8, 98⟩,
  ⟨1023, 866, 2, 8, 98⟩,
  ⟨1023, 868, 2, 8, 98⟩,
  ⟨1023, 869, 2, 10, 110⟩,
  ⟨1023, 872, 2, 8, 98⟩,
  ⟨1023, 873, 2, 10, 110⟩,
  ⟨1023, 874, 2, 10, 110⟩,
  ⟨1023, 880, 2, 8, 98⟩,
  ⟨1023, 882, 2, 10, 110⟩,
  ⟨1023, 884, 2, 10, 110⟩,
  ⟨1023, 896, 2, 6, 60⟩,
  ⟨1023, 897, 2, 8, 80⟩,
  ⟨1023, 898, 2, 8, 80⟩,
  ⟨1023, 900, 2, 8, 80⟩,
  ⟨1023, 901, 2, 8, 96⟩,
  ⟨1023, 904, 2, 8, 80⟩,
  ⟨1023, 905, 2, 8, 96⟩,
  ⟨1023, 906, 2, 8, 96⟩,
  ⟨1023, 912, 2, 8, 80⟩,
  ⟨1023, 914, 2, 8, 96⟩,
  ⟨1023, 916, 2, 8, 96⟩,
  ⟨1023, 928, 2, 8, 80⟩,
  ⟨1023, 929, 2, 8, 98⟩]

theorem erdos1011PriceS10A6L5StarRange1023J3Keys : erdos1011PriceS10A6L5StarRange1023J3Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1023J3Domain 1023 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1023J3Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1023J3Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1023J3 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 692 ≤ J ∧ J < 930)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1023J3Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1023J3Keys erdos1011PriceS10A6L5StarRange1023J3Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1023J3
