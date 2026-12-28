import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1023J2Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (549 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1023J2Table : List Erdos1011PriceWitness := [
  ⟨1023, 549, 2, 6, 74⟩,
  ⟨1023, 552, 2, 6, 60⟩,
  ⟨1023, 553, 2, 6, 74⟩,
  ⟨1023, 554, 2, 6, 74⟩,
  ⟨1023, 560, 2, 6, 60⟩,
  ⟨1023, 562, 2, 6, 74⟩,
  ⟨1023, 564, 2, 6, 74⟩,
  ⟨1023, 576, 2, 4, 40⟩,
  ⟨1023, 577, 2, 6, 60⟩,
  ⟨1023, 578, 2, 6, 60⟩,
  ⟨1023, 580, 2, 6, 60⟩,
  ⟨1023, 581, 2, 6, 74⟩,
  ⟨1023, 584, 2, 6, 60⟩,
  ⟨1023, 585, 2, 6, 74⟩,
  ⟨1023, 586, 2, 6, 74⟩,
  ⟨1023, 592, 2, 6, 60⟩,
  ⟨1023, 594, 2, 6, 74⟩,
  ⟨1023, 596, 2, 6, 74⟩,
  ⟨1023, 608, 2, 6, 60⟩,
  ⟨1023, 609, 2, 6, 74⟩,
  ⟨1023, 610, 2, 6, 74⟩,
  ⟨1023, 612, 2, 6, 74⟩,
  ⟨1023, 616, 2, 6, 74⟩,
  ⟨1023, 624, 2, 6, 74⟩,
  ⟨1023, 640, 2, 4, 40⟩,
  ⟨1023, 641, 2, 6, 60⟩,
  ⟨1023, 642, 2, 6, 60⟩,
  ⟨1023, 644, 2, 6, 60⟩,
  ⟨1023, 645, 2, 6, 74⟩,
  ⟨1023, 648, 2, 6, 60⟩,
  ⟨1023, 649, 2, 6, 74⟩,
  ⟨1023, 650, 2, 6, 74⟩,
  ⟨1023, 656, 2, 6, 60⟩,
  ⟨1023, 658, 2, 6, 74⟩,
  ⟨1023, 660, 2, 6, 74⟩,
  ⟨1023, 672, 2, 6, 60⟩,
  ⟨1023, 673, 2, 6, 74⟩,
  ⟨1023, 674, 2, 6, 74⟩,
  ⟨1023, 676, 2, 6, 74⟩,
  ⟨1023, 680, 2, 6, 74⟩,
  ⟨1023, 688, 2, 6, 74⟩,
  ⟨1023, 704, 2, 6, 60⟩,
  ⟨1023, 705, 2, 6, 74⟩,
  ⟨1023, 706, 2, 6, 74⟩,
  ⟨1023, 708, 2, 6, 74⟩,
  ⟨1023, 712, 2, 6, 74⟩,
  ⟨1023, 720, 2, 6, 74⟩,
  ⟨1023, 736, 2, 6, 74⟩,
  ⟨1023, 768, 2, 4, 40⟩,
  ⟨1023, 769, 2, 6, 60⟩,
  ⟨1023, 770, 2, 6, 60⟩,
  ⟨1023, 772, 2, 6, 60⟩,
  ⟨1023, 773, 2, 6, 74⟩,
  ⟨1023, 776, 2, 6, 60⟩,
  ⟨1023, 777, 2, 6, 74⟩,
  ⟨1023, 778, 2, 6, 74⟩,
  ⟨1023, 784, 2, 6, 60⟩,
  ⟨1023, 786, 2, 6, 74⟩,
  ⟨1023, 788, 2, 6, 74⟩,
  ⟨1023, 800, 2, 6, 60⟩,
  ⟨1023, 801, 2, 6, 74⟩,
  ⟨1023, 802, 2, 6, 74⟩,
  ⟨1023, 804, 2, 6, 74⟩,
  ⟨1023, 808, 2, 6, 74⟩,
  ⟨1023, 816, 2, 6, 74⟩,
  ⟨1023, 832, 2, 6, 60⟩,
  ⟨1023, 833, 2, 6, 74⟩,
  ⟨1023, 834, 2, 6, 74⟩,
  ⟨1023, 836, 2, 6, 74⟩,
  ⟨1023, 840, 2, 6, 74⟩,
  ⟨1023, 848, 2, 6, 74⟩,
  ⟨1023, 864, 2, 6, 74⟩,
  ⟨1023, 896, 2, 6, 60⟩,
  ⟨1023, 897, 2, 6, 74⟩,
  ⟨1023, 898, 2, 6, 74⟩,
  ⟨1023, 900, 2, 6, 74⟩,
  ⟨1023, 904, 2, 6, 74⟩,
  ⟨1023, 912, 2, 6, 74⟩,
  ⟨1023, 928, 2, 6, 74⟩,
  ⟨1023, 960, 2, 6, 74⟩]

theorem erdos1011PriceS10A4L5Range1023J2Keys : erdos1011PriceS10A4L5Range1023J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1023J2Domain 1023 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1023J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1023J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1023J2 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 549 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1023J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1023J2Keys erdos1011PriceS10A4L5Range1023J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1023J2
