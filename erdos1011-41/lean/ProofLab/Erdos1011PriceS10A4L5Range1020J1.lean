import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1020J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (564 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1020J1Table : List Erdos1011PriceWitness := [
  ⟨1020, 564, 3, 6, 86⟩,
  ⟨1020, 576, 3, 5, 58⟩,
  ⟨1020, 580, 3, 6, 74⟩,
  ⟨1020, 584, 3, 6, 75⟩,
  ⟨1020, 592, 3, 6, 74⟩,
  ⟨1020, 596, 3, 6, 86⟩,
  ⟨1020, 608, 3, 6, 75⟩,
  ⟨1020, 612, 3, 8, 87⟩,
  ⟨1020, 616, 3, 8, 86⟩,
  ⟨1020, 624, 3, 8, 87⟩,
  ⟨1020, 640, 3, 5, 58⟩,
  ⟨1020, 644, 3, 6, 74⟩,
  ⟨1020, 648, 3, 6, 75⟩,
  ⟨1020, 656, 3, 6, 74⟩,
  ⟨1020, 660, 3, 6, 86⟩,
  ⟨1020, 672, 3, 6, 75⟩,
  ⟨1020, 676, 3, 8, 87⟩,
  ⟨1020, 680, 3, 8, 86⟩,
  ⟨1020, 688, 3, 8, 87⟩,
  ⟨1020, 704, 3, 6, 75⟩,
  ⟨1020, 708, 3, 8, 87⟩,
  ⟨1020, 712, 3, 8, 86⟩,
  ⟨1020, 720, 3, 8, 87⟩,
  ⟨1020, 736, 2, 8, 84⟩,
  ⟨1020, 768, 3, 5, 58⟩,
  ⟨1020, 772, 3, 6, 74⟩,
  ⟨1020, 776, 3, 6, 75⟩,
  ⟨1020, 784, 3, 6, 74⟩,
  ⟨1020, 788, 3, 6, 86⟩,
  ⟨1020, 800, 3, 6, 75⟩,
  ⟨1020, 804, 3, 8, 87⟩,
  ⟨1020, 808, 3, 8, 86⟩,
  ⟨1020, 816, 3, 8, 87⟩,
  ⟨1020, 832, 3, 6, 75⟩,
  ⟨1020, 836, 3, 8, 87⟩,
  ⟨1020, 840, 3, 8, 86⟩,
  ⟨1020, 848, 3, 8, 87⟩,
  ⟨1020, 864, 2, 8, 84⟩,
  ⟨1020, 896, 3, 6, 75⟩,
  ⟨1020, 900, 3, 8, 87⟩,
  ⟨1020, 904, 3, 8, 86⟩,
  ⟨1020, 912, 3, 8, 87⟩,
  ⟨1020, 928, 2, 8, 84⟩,
  ⟨1020, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1020J1Keys : erdos1011PriceS10A4L5Range1020J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1020J1Domain 1020 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1020J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1020J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1020J1 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 564 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1020J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1020J1Keys erdos1011PriceS10A4L5Range1020J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1020J1
