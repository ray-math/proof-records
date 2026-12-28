import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1013J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (464 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1013J1Table : List Erdos1011PriceWitness := [
  ⟨1013, 464, 3, 8, 93⟩,
  ⟨1013, 480, 2, 8, 80⟩,
  ⟨1013, 512, 4, 4, 42⟩,
  ⟨1013, 513, 4, 4, 68⟩,
  ⟨1013, 516, 4, 4, 66⟩,
  ⟨1013, 517, 4, 4, 86⟩,
  ⟨1013, 528, 4, 4, 68⟩,
  ⟨1013, 532, 4, 4, 86⟩,
  ⟨1013, 544, 4, 6, 68⟩,
  ⟨1013, 545, 4, 6, 88⟩,
  ⟨1013, 548, 4, 6, 86⟩,
  ⟨1013, 549, 3, 6, 100⟩,
  ⟨1013, 560, 4, 6, 88⟩,
  ⟨1013, 564, 3, 6, 100⟩,
  ⟨1013, 576, 4, 6, 68⟩,
  ⟨1013, 577, 4, 6, 88⟩,
  ⟨1013, 580, 4, 6, 86⟩,
  ⟨1013, 581, 3, 6, 100⟩,
  ⟨1013, 592, 4, 6, 88⟩,
  ⟨1013, 596, 3, 6, 100⟩,
  ⟨1013, 608, 3, 8, 83⟩,
  ⟨1013, 609, 3, 8, 93⟩,
  ⟨1013, 612, 3, 8, 94⟩,
  ⟨1013, 624, 3, 8, 93⟩,
  ⟨1013, 640, 4, 6, 68⟩,
  ⟨1013, 641, 4, 6, 88⟩,
  ⟨1013, 644, 4, 6, 86⟩,
  ⟨1013, 645, 3, 6, 100⟩,
  ⟨1013, 656, 4, 6, 88⟩,
  ⟨1013, 660, 3, 6, 100⟩,
  ⟨1013, 672, 3, 8, 83⟩,
  ⟨1013, 673, 3, 8, 93⟩,
  ⟨1013, 676, 3, 8, 94⟩,
  ⟨1013, 688, 3, 8, 93⟩,
  ⟨1013, 704, 3, 8, 83⟩,
  ⟨1013, 705, 3, 8, 93⟩,
  ⟨1013, 708, 3, 8, 94⟩,
  ⟨1013, 720, 3, 8, 93⟩,
  ⟨1013, 736, 2, 8, 80⟩,
  ⟨1013, 768, 4, 6, 68⟩,
  ⟨1013, 769, 4, 6, 88⟩,
  ⟨1013, 772, 4, 6, 86⟩,
  ⟨1013, 773, 3, 6, 100⟩,
  ⟨1013, 784, 4, 6, 88⟩,
  ⟨1013, 788, 3, 6, 100⟩,
  ⟨1013, 800, 3, 8, 83⟩,
  ⟨1013, 801, 3, 8, 93⟩,
  ⟨1013, 804, 3, 8, 94⟩,
  ⟨1013, 816, 3, 8, 93⟩,
  ⟨1013, 832, 3, 8, 83⟩,
  ⟨1013, 833, 3, 8, 93⟩,
  ⟨1013, 836, 3, 8, 94⟩,
  ⟨1013, 848, 3, 8, 93⟩,
  ⟨1013, 864, 2, 8, 80⟩,
  ⟨1013, 896, 3, 8, 83⟩,
  ⟨1013, 897, 3, 8, 93⟩,
  ⟨1013, 900, 3, 8, 94⟩,
  ⟨1013, 912, 3, 8, 93⟩,
  ⟨1013, 928, 2, 8, 80⟩,
  ⟨1013, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L5Range1013J1Keys : erdos1011PriceS10A4L5Range1013J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1013J1Domain 1013 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1013J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1013J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 464 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1013J1Keys erdos1011PriceS10A4L5Range1013J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1013J1
