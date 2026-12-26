import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1011J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (562 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1011J1Table : List Erdos1011PriceWitness := [
  ⟨1011, 562, 3, 6, 86⟩,
  ⟨1011, 576, 3, 5, 58⟩,
  ⟨1011, 577, 3, 6, 75⟩,
  ⟨1011, 578, 3, 6, 74⟩,
  ⟨1011, 592, 3, 6, 74⟩,
  ⟨1011, 594, 3, 6, 86⟩,
  ⟨1011, 608, 3, 6, 75⟩,
  ⟨1011, 609, 3, 8, 86⟩,
  ⟨1011, 610, 3, 8, 87⟩,
  ⟨1011, 624, 3, 8, 87⟩,
  ⟨1011, 640, 3, 5, 58⟩,
  ⟨1011, 641, 3, 6, 75⟩,
  ⟨1011, 642, 3, 6, 74⟩,
  ⟨1011, 656, 3, 6, 74⟩,
  ⟨1011, 658, 3, 6, 86⟩,
  ⟨1011, 672, 3, 6, 75⟩,
  ⟨1011, 673, 3, 8, 86⟩,
  ⟨1011, 674, 3, 8, 87⟩,
  ⟨1011, 688, 3, 8, 87⟩,
  ⟨1011, 704, 3, 6, 75⟩,
  ⟨1011, 705, 3, 8, 86⟩,
  ⟨1011, 706, 3, 8, 87⟩,
  ⟨1011, 720, 3, 8, 87⟩,
  ⟨1011, 736, 2, 8, 84⟩,
  ⟨1011, 768, 3, 5, 58⟩,
  ⟨1011, 769, 3, 6, 75⟩,
  ⟨1011, 770, 3, 6, 74⟩,
  ⟨1011, 784, 3, 6, 74⟩,
  ⟨1011, 786, 3, 6, 86⟩,
  ⟨1011, 800, 3, 6, 75⟩,
  ⟨1011, 801, 3, 8, 86⟩,
  ⟨1011, 802, 3, 8, 87⟩,
  ⟨1011, 816, 3, 8, 87⟩,
  ⟨1011, 832, 3, 6, 75⟩,
  ⟨1011, 833, 3, 8, 86⟩,
  ⟨1011, 834, 3, 8, 87⟩,
  ⟨1011, 848, 3, 8, 87⟩,
  ⟨1011, 864, 2, 8, 84⟩,
  ⟨1011, 896, 3, 6, 75⟩,
  ⟨1011, 897, 3, 8, 86⟩,
  ⟨1011, 898, 3, 8, 87⟩,
  ⟨1011, 912, 3, 8, 87⟩,
  ⟨1011, 928, 2, 8, 84⟩,
  ⟨1011, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range1011J1Keys : erdos1011PriceS10A4L5Range1011J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1011J1Domain 1011 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1011J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1011J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1011J1 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 562 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1011J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1011J1Keys erdos1011PriceS10A4L5Range1011J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1011J1
