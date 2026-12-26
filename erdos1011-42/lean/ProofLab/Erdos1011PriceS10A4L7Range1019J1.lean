import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1019J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1019J1Table : List Erdos1011PriceWitness := [
  ⟨1019, 513, 3, 5, 58⟩,
  ⟨1019, 514, 3, 3, 56⟩,
  ⟨1019, 520, 3, 3, 56⟩,
  ⟨1019, 521, 3, 5, 76⟩,
  ⟨1019, 522, 3, 5, 76⟩,
  ⟨1019, 528, 3, 5, 58⟩,
  ⟨1019, 529, 2, 6, 78⟩,
  ⟨1019, 530, 3, 5, 76⟩,
  ⟨1019, 544, 3, 5, 58⟩,
  ⟨1019, 545, 3, 6, 78⟩,
  ⟨1019, 546, 3, 5, 76⟩,
  ⟨1019, 552, 3, 5, 76⟩,
  ⟨1019, 553, 3, 6, 92⟩,
  ⟨1019, 554, 3, 6, 91⟩,
  ⟨1019, 576, 3, 5, 58⟩,
  ⟨1019, 578, 3, 5, 76⟩,
  ⟨1019, 584, 3, 5, 76⟩,
  ⟨1019, 586, 3, 6, 91⟩,
  ⟨1019, 592, 3, 6, 78⟩,
  ⟨1019, 594, 3, 6, 92⟩,
  ⟨1019, 640, 3, 5, 58⟩,
  ⟨1019, 641, 2, 6, 74⟩,
  ⟨1019, 642, 3, 5, 76⟩,
  ⟨1019, 648, 3, 5, 76⟩,
  ⟨1019, 649, 2, 6, 86⟩,
  ⟨1019, 650, 3, 6, 91⟩,
  ⟨1019, 656, 2, 6, 74⟩,
  ⟨1019, 657, 2, 8, 82⟩,
  ⟨1019, 658, 2, 6, 86⟩,
  ⟨1019, 672, 2, 6, 78⟩,
  ⟨1019, 673, 2, 8, 86⟩,
  ⟨1019, 674, 2, 6, 90⟩,
  ⟨1019, 680, 2, 6, 90⟩,
  ⟨1019, 704, 2, 6, 78⟩,
  ⟨1019, 706, 2, 6, 90⟩,
  ⟨1019, 712, 2, 6, 90⟩,
  ⟨1019, 720, 2, 8, 86⟩,
  ⟨1019, 768, 3, 5, 58⟩,
  ⟨1019, 769, 2, 6, 74⟩,
  ⟨1019, 770, 3, 5, 76⟩,
  ⟨1019, 776, 3, 5, 76⟩,
  ⟨1019, 777, 2, 6, 86⟩,
  ⟨1019, 778, 3, 6, 91⟩,
  ⟨1019, 784, 2, 6, 74⟩,
  ⟨1019, 785, 2, 8, 82⟩,
  ⟨1019, 786, 2, 6, 86⟩,
  ⟨1019, 800, 2, 6, 78⟩,
  ⟨1019, 801, 2, 8, 86⟩,
  ⟨1019, 802, 2, 6, 90⟩,
  ⟨1019, 808, 2, 6, 90⟩,
  ⟨1019, 832, 2, 6, 78⟩,
  ⟨1019, 834, 2, 6, 90⟩,
  ⟨1019, 840, 2, 6, 90⟩,
  ⟨1019, 848, 2, 8, 86⟩,
  ⟨1019, 896, 2, 6, 70⟩,
  ⟨1019, 897, 2, 8, 80⟩,
  ⟨1019, 898, 2, 6, 82⟩,
  ⟨1019, 904, 2, 6, 82⟩,
  ⟨1019, 912, 2, 8, 80⟩,
  ⟨1019, 928, 2, 8, 82⟩,
  ⟨1019, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L7Range1019J1Keys : erdos1011PriceS10A4L7Range1019J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1019J1Domain 1019 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1019J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1019J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1019J1 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1019J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1019J1Keys erdos1011PriceS10A4L7Range1019J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1019J1
