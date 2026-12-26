import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1014J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (464 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1014J1Table : List Erdos1011PriceWitness := [
  ⟨1014, 464, 3, 8, 94⟩,
  ⟨1014, 480, 2, 8, 80⟩,
  ⟨1014, 512, 4, 4, 42⟩,
  ⟨1014, 514, 4, 4, 68⟩,
  ⟨1014, 516, 4, 4, 68⟩,
  ⟨1014, 528, 4, 4, 66⟩,
  ⟨1014, 530, 4, 4, 86⟩,
  ⟨1014, 532, 4, 4, 86⟩,
  ⟨1014, 544, 4, 6, 68⟩,
  ⟨1014, 546, 4, 6, 88⟩,
  ⟨1014, 548, 4, 6, 88⟩,
  ⟨1014, 560, 4, 6, 86⟩,
  ⟨1014, 562, 3, 6, 100⟩,
  ⟨1014, 564, 3, 6, 100⟩,
  ⟨1014, 576, 4, 6, 68⟩,
  ⟨1014, 578, 4, 6, 88⟩,
  ⟨1014, 580, 4, 6, 88⟩,
  ⟨1014, 592, 4, 6, 86⟩,
  ⟨1014, 594, 3, 6, 100⟩,
  ⟨1014, 596, 3, 6, 100⟩,
  ⟨1014, 608, 3, 8, 83⟩,
  ⟨1014, 610, 3, 8, 93⟩,
  ⟨1014, 612, 3, 8, 93⟩,
  ⟨1014, 624, 3, 8, 94⟩,
  ⟨1014, 640, 4, 6, 68⟩,
  ⟨1014, 642, 4, 6, 88⟩,
  ⟨1014, 644, 4, 6, 88⟩,
  ⟨1014, 656, 4, 6, 86⟩,
  ⟨1014, 658, 3, 6, 100⟩,
  ⟨1014, 660, 3, 6, 100⟩,
  ⟨1014, 672, 3, 8, 83⟩,
  ⟨1014, 674, 3, 8, 93⟩,
  ⟨1014, 676, 3, 8, 93⟩,
  ⟨1014, 688, 3, 8, 94⟩,
  ⟨1014, 704, 3, 8, 83⟩,
  ⟨1014, 706, 3, 8, 93⟩,
  ⟨1014, 708, 3, 8, 93⟩,
  ⟨1014, 720, 3, 8, 94⟩,
  ⟨1014, 736, 2, 8, 80⟩,
  ⟨1014, 768, 4, 6, 68⟩,
  ⟨1014, 770, 4, 6, 88⟩,
  ⟨1014, 772, 4, 6, 88⟩,
  ⟨1014, 784, 4, 6, 86⟩,
  ⟨1014, 786, 3, 6, 100⟩,
  ⟨1014, 788, 3, 6, 100⟩,
  ⟨1014, 800, 3, 8, 83⟩,
  ⟨1014, 802, 3, 8, 93⟩,
  ⟨1014, 804, 3, 8, 93⟩,
  ⟨1014, 816, 3, 8, 94⟩,
  ⟨1014, 832, 3, 8, 83⟩,
  ⟨1014, 834, 3, 8, 93⟩,
  ⟨1014, 836, 3, 8, 93⟩,
  ⟨1014, 848, 3, 8, 94⟩,
  ⟨1014, 864, 2, 8, 80⟩,
  ⟨1014, 896, 3, 8, 83⟩,
  ⟨1014, 898, 3, 8, 93⟩,
  ⟨1014, 900, 3, 8, 93⟩,
  ⟨1014, 912, 3, 8, 94⟩,
  ⟨1014, 928, 2, 8, 80⟩,
  ⟨1014, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L5Range1014J1Keys : erdos1011PriceS10A4L5Range1014J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1014J1Domain 1014 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1014J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1014J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1014J1 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 464 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1014J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1014J1Keys erdos1011PriceS10A4L5Range1014J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1014J1
