import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1015J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 513, 3, 5, 58⟩,
  ⟨1015, 514, 3, 5, 58⟩,
  ⟨1015, 516, 3, 3, 56⟩,
  ⟨1015, 517, 3, 5, 76⟩,
  ⟨1015, 528, 3, 3, 56⟩,
  ⟨1015, 529, 3, 5, 76⟩,
  ⟨1015, 530, 3, 5, 76⟩,
  ⟨1015, 532, 3, 5, 76⟩,
  ⟨1015, 533, 3, 6, 91⟩,
  ⟨1015, 544, 3, 5, 58⟩,
  ⟨1015, 545, 3, 6, 78⟩,
  ⟨1015, 546, 2, 6, 78⟩,
  ⟨1015, 548, 3, 5, 76⟩,
  ⟨1015, 549, 3, 6, 92⟩,
  ⟨1015, 576, 3, 5, 58⟩,
  ⟨1015, 578, 3, 6, 78⟩,
  ⟨1015, 580, 3, 5, 76⟩,
  ⟨1015, 592, 3, 5, 76⟩,
  ⟨1015, 594, 3, 6, 92⟩,
  ⟨1015, 596, 3, 6, 91⟩,
  ⟨1015, 640, 3, 5, 58⟩,
  ⟨1015, 641, 2, 6, 78⟩,
  ⟨1015, 642, 2, 6, 74⟩,
  ⟨1015, 644, 3, 5, 76⟩,
  ⟨1015, 645, 2, 6, 90⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 657, 2, 6, 90⟩,
  ⟨1015, 658, 2, 6, 86⟩,
  ⟨1015, 660, 3, 6, 91⟩,
  ⟨1015, 672, 2, 6, 74⟩,
  ⟨1015, 673, 2, 8, 86⟩,
  ⟨1015, 674, 2, 8, 82⟩,
  ⟨1015, 676, 2, 6, 86⟩,
  ⟨1015, 704, 2, 6, 78⟩,
  ⟨1015, 706, 2, 8, 86⟩,
  ⟨1015, 708, 2, 6, 90⟩,
  ⟨1015, 720, 2, 6, 90⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 769, 2, 6, 78⟩,
  ⟨1015, 770, 2, 6, 74⟩,
  ⟨1015, 772, 3, 5, 76⟩,
  ⟨1015, 773, 2, 6, 90⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 785, 2, 6, 90⟩,
  ⟨1015, 786, 2, 6, 86⟩,
  ⟨1015, 788, 3, 6, 91⟩,
  ⟨1015, 800, 2, 6, 74⟩,
  ⟨1015, 801, 2, 8, 86⟩,
  ⟨1015, 802, 2, 8, 82⟩,
  ⟨1015, 804, 2, 6, 86⟩,
  ⟨1015, 832, 2, 6, 78⟩,
  ⟨1015, 834, 2, 8, 86⟩,
  ⟨1015, 836, 2, 6, 90⟩,
  ⟨1015, 848, 2, 6, 90⟩,
  ⟨1015, 896, 2, 6, 70⟩,
  ⟨1015, 897, 2, 8, 82⟩,
  ⟨1015, 898, 2, 8, 80⟩,
  ⟨1015, 900, 2, 6, 82⟩,
  ⟨1015, 912, 2, 6, 82⟩,
  ⟨1015, 928, 2, 8, 80⟩,
  ⟨1015, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L7Range1015J1Keys : erdos1011PriceS10A4L7Range1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1015J1Domain 1015 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1015J1Keys erdos1011PriceS10A4L7Range1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1015J1
