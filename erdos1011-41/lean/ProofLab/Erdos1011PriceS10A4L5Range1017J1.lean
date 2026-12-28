import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1017J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (560 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1017J1Table : List Erdos1011PriceWitness := [
  ⟨1017, 560, 3, 6, 75⟩,
  ⟨1017, 576, 3, 5, 58⟩,
  ⟨1017, 577, 3, 6, 74⟩,
  ⟨1017, 584, 3, 6, 74⟩,
  ⟨1017, 585, 3, 6, 86⟩,
  ⟨1017, 592, 3, 6, 75⟩,
  ⟨1017, 608, 3, 6, 75⟩,
  ⟨1017, 609, 3, 8, 87⟩,
  ⟨1017, 616, 3, 8, 87⟩,
  ⟨1017, 624, 3, 8, 86⟩,
  ⟨1017, 640, 3, 5, 58⟩,
  ⟨1017, 641, 3, 6, 74⟩,
  ⟨1017, 648, 3, 6, 74⟩,
  ⟨1017, 649, 3, 6, 86⟩,
  ⟨1017, 656, 3, 6, 75⟩,
  ⟨1017, 672, 3, 6, 75⟩,
  ⟨1017, 673, 3, 8, 87⟩,
  ⟨1017, 680, 3, 8, 87⟩,
  ⟨1017, 688, 3, 8, 86⟩,
  ⟨1017, 704, 3, 6, 75⟩,
  ⟨1017, 705, 3, 8, 87⟩,
  ⟨1017, 712, 3, 8, 87⟩,
  ⟨1017, 720, 3, 8, 86⟩,
  ⟨1017, 736, 2, 8, 84⟩,
  ⟨1017, 768, 3, 5, 58⟩,
  ⟨1017, 769, 3, 6, 74⟩,
  ⟨1017, 776, 3, 6, 74⟩,
  ⟨1017, 777, 3, 6, 86⟩,
  ⟨1017, 784, 3, 6, 75⟩,
  ⟨1017, 800, 3, 6, 75⟩,
  ⟨1017, 801, 3, 8, 87⟩,
  ⟨1017, 808, 3, 8, 87⟩,
  ⟨1017, 816, 3, 8, 86⟩,
  ⟨1017, 832, 3, 6, 75⟩,
  ⟨1017, 833, 3, 8, 87⟩,
  ⟨1017, 840, 3, 8, 87⟩,
  ⟨1017, 848, 3, 8, 86⟩,
  ⟨1017, 864, 2, 8, 84⟩,
  ⟨1017, 896, 3, 6, 75⟩,
  ⟨1017, 897, 3, 8, 87⟩,
  ⟨1017, 904, 3, 8, 87⟩,
  ⟨1017, 912, 3, 8, 86⟩,
  ⟨1017, 928, 2, 8, 84⟩,
  ⟨1017, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1017J1Keys : erdos1011PriceS10A4L5Range1017J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1017J1Domain 1017 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1017J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1017J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1017J1 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 560 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1017J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1017J1Keys erdos1011PriceS10A4L5Range1017J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1017J1
