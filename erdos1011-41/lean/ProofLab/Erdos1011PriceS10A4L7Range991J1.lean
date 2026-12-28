import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range991J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (513 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range991J1Table : List Erdos1011PriceWitness := [
  ⟨991, 513, 3, 5, 58⟩,
  ⟨991, 514, 3, 5, 58⟩,
  ⟨991, 516, 3, 5, 58⟩,
  ⟨991, 517, 3, 6, 78⟩,
  ⟨991, 520, 3, 5, 58⟩,
  ⟨991, 521, 2, 6, 78⟩,
  ⟨991, 522, 3, 6, 78⟩,
  ⟨991, 528, 3, 3, 56⟩,
  ⟨991, 529, 3, 5, 76⟩,
  ⟨991, 530, 3, 5, 76⟩,
  ⟨991, 532, 3, 5, 76⟩,
  ⟨991, 533, 3, 6, 92⟩,
  ⟨991, 576, 3, 3, 56⟩,
  ⟨991, 578, 3, 5, 76⟩,
  ⟨991, 580, 3, 5, 76⟩,
  ⟨991, 584, 3, 5, 76⟩,
  ⟨991, 586, 3, 6, 92⟩,
  ⟨991, 592, 3, 5, 76⟩,
  ⟨991, 594, 3, 6, 91⟩,
  ⟨991, 596, 3, 6, 91⟩,
  ⟨991, 640, 3, 5, 58⟩,
  ⟨991, 641, 2, 6, 74⟩,
  ⟨991, 642, 2, 6, 78⟩,
  ⟨991, 644, 2, 6, 78⟩,
  ⟨991, 645, 2, 8, 86⟩,
  ⟨991, 648, 2, 6, 74⟩,
  ⟨991, 649, 2, 8, 82⟩,
  ⟨991, 650, 2, 8, 86⟩,
  ⟨991, 656, 3, 5, 76⟩,
  ⟨991, 657, 2, 6, 86⟩,
  ⟨991, 658, 2, 6, 90⟩,
  ⟨991, 660, 2, 6, 90⟩,
  ⟨991, 704, 3, 5, 76⟩,
  ⟨991, 706, 2, 6, 90⟩,
  ⟨991, 708, 2, 6, 90⟩,
  ⟨991, 712, 2, 6, 86⟩,
  ⟨991, 720, 3, 6, 91⟩,
  ⟨991, 768, 3, 5, 58⟩,
  ⟨991, 769, 2, 6, 74⟩,
  ⟨991, 770, 2, 6, 78⟩,
  ⟨991, 772, 2, 6, 78⟩,
  ⟨991, 773, 2, 8, 86⟩,
  ⟨991, 776, 2, 6, 74⟩,
  ⟨991, 777, 2, 8, 82⟩,
  ⟨991, 778, 2, 8, 86⟩,
  ⟨991, 784, 3, 5, 76⟩,
  ⟨991, 785, 2, 6, 86⟩,
  ⟨991, 786, 2, 6, 90⟩,
  ⟨991, 788, 2, 6, 90⟩,
  ⟨991, 832, 3, 5, 76⟩,
  ⟨991, 834, 2, 6, 90⟩,
  ⟨991, 836, 2, 6, 90⟩,
  ⟨991, 840, 2, 6, 86⟩,
  ⟨991, 848, 3, 6, 91⟩,
  ⟨991, 896, 2, 6, 70⟩,
  ⟨991, 897, 2, 8, 80⟩,
  ⟨991, 898, 2, 8, 82⟩,
  ⟨991, 900, 2, 8, 82⟩,
  ⟨991, 904, 2, 8, 80⟩,
  ⟨991, 912, 2, 6, 82⟩,
  ⟨991, 960, 2, 6, 82⟩]

theorem erdos1011PriceS10A4L7Range991J1Keys : erdos1011PriceS10A4L7Range991J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range991J1Domain 991 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range991J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range991J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range991J1 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 513 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range991J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range991J1Keys erdos1011PriceS10A4L7Range991J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range991J1
