import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1006J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (554 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1006J1Table : List Erdos1011PriceWitness := [
  ⟨1006, 554, 3, 6, 86⟩,
  ⟨1006, 576, 3, 5, 58⟩,
  ⟨1006, 578, 3, 6, 74⟩,
  ⟨1006, 580, 3, 6, 75⟩,
  ⟨1006, 584, 3, 6, 74⟩,
  ⟨1006, 586, 3, 6, 86⟩,
  ⟨1006, 608, 3, 6, 75⟩,
  ⟨1006, 610, 3, 8, 87⟩,
  ⟨1006, 612, 3, 8, 86⟩,
  ⟨1006, 616, 3, 8, 87⟩,
  ⟨1006, 640, 3, 5, 58⟩,
  ⟨1006, 642, 3, 6, 74⟩,
  ⟨1006, 644, 3, 6, 75⟩,
  ⟨1006, 648, 3, 6, 74⟩,
  ⟨1006, 650, 3, 6, 86⟩,
  ⟨1006, 672, 3, 6, 75⟩,
  ⟨1006, 674, 3, 8, 87⟩,
  ⟨1006, 676, 3, 8, 86⟩,
  ⟨1006, 680, 3, 8, 87⟩,
  ⟨1006, 704, 3, 6, 75⟩,
  ⟨1006, 706, 3, 8, 87⟩,
  ⟨1006, 708, 3, 8, 86⟩,
  ⟨1006, 712, 3, 8, 87⟩,
  ⟨1006, 736, 2, 8, 84⟩,
  ⟨1006, 768, 3, 5, 58⟩,
  ⟨1006, 770, 3, 6, 74⟩,
  ⟨1006, 772, 3, 6, 75⟩,
  ⟨1006, 776, 3, 6, 74⟩,
  ⟨1006, 778, 3, 6, 86⟩,
  ⟨1006, 800, 3, 6, 75⟩,
  ⟨1006, 802, 3, 8, 87⟩,
  ⟨1006, 804, 3, 8, 86⟩,
  ⟨1006, 808, 3, 8, 87⟩,
  ⟨1006, 832, 3, 6, 75⟩,
  ⟨1006, 834, 3, 8, 87⟩,
  ⟨1006, 836, 3, 8, 86⟩,
  ⟨1006, 840, 3, 8, 87⟩,
  ⟨1006, 864, 2, 8, 84⟩,
  ⟨1006, 896, 3, 6, 75⟩,
  ⟨1006, 898, 3, 8, 87⟩,
  ⟨1006, 900, 3, 8, 86⟩,
  ⟨1006, 904, 3, 8, 87⟩,
  ⟨1006, 928, 2, 8, 84⟩,
  ⟨1006, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1006J1Keys : erdos1011PriceS10A4L5Range1006J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1006J1Domain 1006 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1006J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1006J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1006J1 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 554 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1006J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1006J1Keys erdos1011PriceS10A4L5Range1006J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1006J1
