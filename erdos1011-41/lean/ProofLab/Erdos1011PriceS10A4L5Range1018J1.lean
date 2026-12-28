import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1018J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (464 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1018J1Table : List Erdos1011PriceWitness := [
  ⟨1018, 464, 3, 8, 93⟩,
  ⟨1018, 480, 2, 8, 80⟩,
  ⟨1018, 512, 4, 4, 42⟩,
  ⟨1018, 514, 4, 4, 66⟩,
  ⟨1018, 520, 4, 4, 68⟩,
  ⟨1018, 522, 4, 4, 86⟩,
  ⟨1018, 528, 4, 4, 68⟩,
  ⟨1018, 530, 4, 4, 86⟩,
  ⟨1018, 544, 4, 6, 68⟩,
  ⟨1018, 546, 4, 6, 86⟩,
  ⟨1018, 552, 4, 6, 88⟩,
  ⟨1018, 554, 3, 6, 100⟩,
  ⟨1018, 560, 4, 6, 88⟩,
  ⟨1018, 562, 3, 6, 100⟩,
  ⟨1018, 576, 4, 6, 68⟩,
  ⟨1018, 578, 4, 6, 86⟩,
  ⟨1018, 584, 4, 6, 88⟩,
  ⟨1018, 586, 3, 6, 100⟩,
  ⟨1018, 592, 4, 6, 88⟩,
  ⟨1018, 594, 3, 6, 100⟩,
  ⟨1018, 608, 3, 8, 83⟩,
  ⟨1018, 610, 3, 8, 94⟩,
  ⟨1018, 616, 3, 8, 93⟩,
  ⟨1018, 624, 3, 8, 93⟩,
  ⟨1018, 640, 4, 6, 68⟩,
  ⟨1018, 642, 4, 6, 86⟩,
  ⟨1018, 648, 4, 6, 88⟩,
  ⟨1018, 650, 3, 6, 100⟩,
  ⟨1018, 656, 4, 6, 88⟩,
  ⟨1018, 658, 3, 6, 100⟩,
  ⟨1018, 672, 3, 8, 83⟩,
  ⟨1018, 674, 3, 8, 94⟩,
  ⟨1018, 680, 3, 8, 93⟩,
  ⟨1018, 688, 3, 8, 93⟩,
  ⟨1018, 704, 3, 8, 83⟩,
  ⟨1018, 706, 3, 8, 94⟩,
  ⟨1018, 712, 3, 8, 93⟩,
  ⟨1018, 720, 3, 8, 93⟩,
  ⟨1018, 736, 2, 8, 80⟩,
  ⟨1018, 768, 4, 6, 68⟩,
  ⟨1018, 770, 4, 6, 86⟩,
  ⟨1018, 776, 4, 6, 88⟩,
  ⟨1018, 778, 3, 6, 100⟩,
  ⟨1018, 784, 4, 6, 88⟩,
  ⟨1018, 786, 3, 6, 100⟩,
  ⟨1018, 800, 3, 8, 83⟩,
  ⟨1018, 802, 3, 8, 94⟩,
  ⟨1018, 808, 3, 8, 93⟩,
  ⟨1018, 816, 3, 8, 93⟩,
  ⟨1018, 832, 3, 8, 83⟩,
  ⟨1018, 834, 3, 8, 94⟩,
  ⟨1018, 840, 3, 8, 93⟩,
  ⟨1018, 848, 3, 8, 93⟩,
  ⟨1018, 864, 2, 8, 80⟩,
  ⟨1018, 896, 3, 8, 83⟩,
  ⟨1018, 898, 3, 8, 94⟩,
  ⟨1018, 904, 3, 8, 93⟩,
  ⟨1018, 912, 3, 8, 93⟩,
  ⟨1018, 928, 2, 8, 80⟩,
  ⟨1018, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L5Range1018J1Keys : erdos1011PriceS10A4L5Range1018J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1018J1Domain 1018 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1018J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1018J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1018J1 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 464 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1018J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1018J1Keys erdos1011PriceS10A4L5Range1018J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1018J1
