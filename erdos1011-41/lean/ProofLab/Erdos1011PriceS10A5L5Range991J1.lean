import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range991J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (453 ≤ J ∧ J < 906))
def erdos1011PriceS10A5L5Range991J1Table : List Erdos1011PriceWitness := [
  ⟨991, 453, 2, 10, 112⟩,
  ⟨991, 456, 3, 8, 99⟩,
  ⟨991, 457, 2, 10, 112⟩,
  ⟨991, 458, 2, 10, 112⟩,
  ⟨991, 464, 3, 8, 99⟩,
  ⟨991, 466, 2, 10, 112⟩,
  ⟨991, 468, 2, 10, 112⟩,
  ⟨991, 512, 3, 3, 36⟩,
  ⟨991, 513, 3, 5, 60⟩,
  ⟨991, 514, 3, 5, 60⟩,
  ⟨991, 516, 3, 5, 60⟩,
  ⟨991, 517, 3, 7, 82⟩,
  ⟨991, 520, 3, 5, 60⟩,
  ⟨991, 521, 3, 7, 82⟩,
  ⟨991, 522, 3, 7, 82⟩,
  ⟨991, 528, 3, 5, 60⟩,
  ⟨991, 530, 3, 7, 82⟩,
  ⟨991, 532, 3, 7, 82⟩,
  ⟨991, 576, 3, 5, 60⟩,
  ⟨991, 577, 3, 7, 82⟩,
  ⟨991, 578, 3, 7, 82⟩,
  ⟨991, 580, 3, 7, 82⟩,
  ⟨991, 581, 3, 8, 99⟩,
  ⟨991, 584, 3, 7, 82⟩,
  ⟨991, 585, 3, 8, 99⟩,
  ⟨991, 586, 3, 8, 99⟩,
  ⟨991, 592, 3, 7, 82⟩,
  ⟨991, 594, 3, 8, 99⟩,
  ⟨991, 596, 3, 8, 99⟩,
  ⟨991, 640, 3, 5, 60⟩,
  ⟨991, 641, 3, 7, 82⟩,
  ⟨991, 642, 3, 7, 82⟩,
  ⟨991, 644, 3, 7, 82⟩,
  ⟨991, 645, 3, 8, 99⟩,
  ⟨991, 648, 3, 7, 82⟩,
  ⟨991, 649, 3, 8, 99⟩,
  ⟨991, 650, 3, 8, 99⟩,
  ⟨991, 656, 3, 7, 82⟩,
  ⟨991, 658, 3, 8, 99⟩,
  ⟨991, 660, 3, 8, 99⟩,
  ⟨991, 704, 3, 7, 82⟩,
  ⟨991, 705, 3, 8, 99⟩,
  ⟨991, 706, 3, 8, 99⟩,
  ⟨991, 708, 3, 8, 99⟩,
  ⟨991, 709, 2, 10, 112⟩,
  ⟨991, 712, 3, 8, 99⟩,
  ⟨991, 713, 2, 10, 112⟩,
  ⟨991, 714, 2, 10, 112⟩,
  ⟨991, 720, 3, 8, 99⟩,
  ⟨991, 722, 2, 10, 112⟩,
  ⟨991, 724, 2, 10, 112⟩,
  ⟨991, 768, 3, 5, 60⟩,
  ⟨991, 769, 3, 7, 82⟩,
  ⟨991, 770, 3, 7, 82⟩,
  ⟨991, 772, 3, 7, 82⟩,
  ⟨991, 773, 3, 8, 99⟩,
  ⟨991, 776, 3, 7, 82⟩,
  ⟨991, 777, 3, 8, 99⟩,
  ⟨991, 778, 3, 8, 99⟩,
  ⟨991, 784, 3, 7, 82⟩,
  ⟨991, 786, 3, 8, 99⟩,
  ⟨991, 788, 3, 8, 99⟩,
  ⟨991, 832, 3, 7, 82⟩,
  ⟨991, 833, 3, 8, 99⟩,
  ⟨991, 834, 3, 8, 99⟩,
  ⟨991, 836, 3, 8, 99⟩,
  ⟨991, 837, 2, 10, 112⟩,
  ⟨991, 840, 3, 8, 99⟩,
  ⟨991, 841, 2, 10, 112⟩,
  ⟨991, 842, 2, 10, 112⟩,
  ⟨991, 848, 3, 8, 99⟩,
  ⟨991, 850, 2, 10, 112⟩,
  ⟨991, 852, 2, 10, 112⟩,
  ⟨991, 896, 3, 7, 82⟩,
  ⟨991, 897, 3, 8, 99⟩,
  ⟨991, 898, 3, 8, 99⟩,
  ⟨991, 900, 3, 8, 99⟩,
  ⟨991, 901, 2, 10, 112⟩,
  ⟨991, 904, 3, 8, 99⟩,
  ⟨991, 905, 2, 10, 112⟩]

theorem erdos1011PriceS10A5L5Range991J1Keys : erdos1011PriceS10A5L5Range991J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range991J1Domain 991 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range991J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range991J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range991J1 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 453 ≤ J ∧ J < 906)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range991J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range991J1Keys erdos1011PriceS10A5L5Range991J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range991J1
