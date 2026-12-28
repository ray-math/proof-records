import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1021J2Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (641 ≤ J ∧ J < 961))
def erdos1011PriceS10A7L5EdgeRange1021J2Table : List Erdos1011PriceWitness := [
  ⟨1021, 641, 3, 5, 76⟩,
  ⟨1021, 644, 3, 5, 76⟩,
  ⟨1021, 645, 3, 6, 94⟩,
  ⟨1021, 648, 3, 7, 80⟩,
  ⟨1021, 649, 3, 7, 94⟩,
  ⟨1021, 656, 3, 7, 80⟩,
  ⟨1021, 660, 3, 7, 94⟩,
  ⟨1021, 672, 3, 7, 80⟩,
  ⟨1021, 673, 2, 8, 94⟩,
  ⟨1021, 676, 2, 8, 94⟩,
  ⟨1021, 677, 3, 8, 108⟩,
  ⟨1021, 680, 2, 8, 94⟩,
  ⟨1021, 681, 2, 10, 104⟩,
  ⟨1021, 688, 2, 8, 94⟩,
  ⟨1021, 692, 2, 10, 104⟩,
  ⟨1021, 704, 3, 7, 80⟩,
  ⟨1021, 705, 2, 8, 94⟩,
  ⟨1021, 708, 2, 8, 94⟩,
  ⟨1021, 709, 3, 8, 108⟩,
  ⟨1021, 712, 2, 8, 94⟩,
  ⟨1021, 713, 2, 10, 104⟩,
  ⟨1021, 720, 2, 8, 94⟩,
  ⟨1021, 724, 2, 10, 104⟩,
  ⟨1021, 736, 2, 10, 90⟩,
  ⟨1021, 737, 2, 10, 100⟩,
  ⟨1021, 740, 2, 10, 100⟩,
  ⟨1021, 741, 2, 10, 110⟩,
  ⟨1021, 744, 2, 10, 100⟩,
  ⟨1021, 745, 2, 10, 110⟩,
  ⟨1021, 752, 2, 10, 100⟩,
  ⟨1021, 756, 2, 10, 110⟩,
  ⟨1021, 768, 3, 5, 58⟩,
  ⟨1021, 769, 3, 5, 76⟩,
  ⟨1021, 772, 3, 5, 76⟩,
  ⟨1021, 773, 3, 6, 94⟩,
  ⟨1021, 776, 3, 7, 80⟩,
  ⟨1021, 777, 3, 7, 94⟩,
  ⟨1021, 784, 3, 7, 80⟩,
  ⟨1021, 788, 3, 7, 94⟩,
  ⟨1021, 800, 3, 7, 80⟩,
  ⟨1021, 801, 2, 8, 94⟩,
  ⟨1021, 804, 2, 8, 94⟩,
  ⟨1021, 805, 3, 8, 108⟩,
  ⟨1021, 808, 2, 8, 94⟩,
  ⟨1021, 809, 2, 10, 104⟩,
  ⟨1021, 816, 2, 8, 94⟩,
  ⟨1021, 820, 2, 10, 104⟩,
  ⟨1021, 832, 3, 7, 80⟩,
  ⟨1021, 833, 2, 8, 94⟩,
  ⟨1021, 836, 2, 8, 94⟩,
  ⟨1021, 837, 3, 8, 108⟩,
  ⟨1021, 840, 2, 8, 94⟩,
  ⟨1021, 841, 2, 10, 104⟩,
  ⟨1021, 848, 2, 8, 94⟩,
  ⟨1021, 852, 2, 10, 104⟩,
  ⟨1021, 864, 2, 10, 90⟩,
  ⟨1021, 865, 2, 10, 100⟩,
  ⟨1021, 868, 2, 10, 100⟩,
  ⟨1021, 869, 2, 10, 110⟩,
  ⟨1021, 872, 2, 10, 100⟩,
  ⟨1021, 873, 2, 10, 110⟩,
  ⟨1021, 880, 2, 10, 100⟩,
  ⟨1021, 884, 2, 10, 110⟩,
  ⟨1021, 896, 3, 7, 80⟩,
  ⟨1021, 897, 2, 8, 94⟩,
  ⟨1021, 900, 2, 8, 94⟩,
  ⟨1021, 901, 3, 8, 108⟩,
  ⟨1021, 904, 2, 8, 94⟩,
  ⟨1021, 905, 2, 10, 104⟩,
  ⟨1021, 912, 2, 8, 94⟩,
  ⟨1021, 916, 2, 10, 104⟩,
  ⟨1021, 928, 2, 10, 90⟩,
  ⟨1021, 929, 2, 10, 100⟩,
  ⟨1021, 932, 2, 10, 100⟩,
  ⟨1021, 933, 2, 10, 110⟩,
  ⟨1021, 936, 2, 10, 100⟩,
  ⟨1021, 937, 2, 10, 110⟩,
  ⟨1021, 944, 2, 10, 100⟩,
  ⟨1021, 948, 2, 10, 110⟩,
  ⟨1021, 960, 2, 10, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange1021J2Keys : erdos1011PriceS10A7L5EdgeRange1021J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1021J2Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1021J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1021J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1021J2 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 641 ≤ J ∧ J < 961)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1021J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1021J2Keys erdos1011PriceS10A7L5EdgeRange1021J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1021J2
