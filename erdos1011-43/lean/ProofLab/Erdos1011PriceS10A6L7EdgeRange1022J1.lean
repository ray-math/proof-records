import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1022J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (464 ≤ J ∧ J < 962))
def erdos1011PriceS10A6L7EdgeRange1022J1Table : List Erdos1011PriceWitness := [
  ⟨1022, 464, 2, 8, 94⟩,
  ⟨1022, 466, 2, 8, 106⟩,
  ⟨1022, 468, 2, 8, 102⟩,
  ⟨1022, 512, 3, 3, 34⟩,
  ⟨1022, 514, 3, 3, 56⟩,
  ⟨1022, 516, 3, 5, 58⟩,
  ⟨1022, 520, 3, 5, 58⟩,
  ⟨1022, 522, 3, 5, 76⟩,
  ⟨1022, 528, 3, 5, 58⟩,
  ⟨1022, 530, 3, 5, 76⟩,
  ⟨1022, 532, 3, 6, 80⟩,
  ⟨1022, 544, 3, 5, 58⟩,
  ⟨1022, 546, 3, 5, 76⟩,
  ⟨1022, 548, 3, 6, 80⟩,
  ⟨1022, 552, 3, 6, 80⟩,
  ⟨1022, 554, 3, 7, 94⟩,
  ⟨1022, 576, 3, 3, 56⟩,
  ⟨1022, 578, 3, 5, 76⟩,
  ⟨1022, 580, 3, 5, 76⟩,
  ⟨1022, 584, 3, 5, 76⟩,
  ⟨1022, 586, 3, 6, 93⟩,
  ⟨1022, 592, 3, 5, 76⟩,
  ⟨1022, 594, 3, 6, 93⟩,
  ⟨1022, 596, 3, 7, 94⟩,
  ⟨1022, 640, 3, 5, 58⟩,
  ⟨1022, 642, 3, 5, 76⟩,
  ⟨1022, 644, 2, 8, 78⟩,
  ⟨1022, 648, 3, 6, 80⟩,
  ⟨1022, 650, 2, 8, 94⟩,
  ⟨1022, 656, 3, 6, 80⟩,
  ⟨1022, 658, 2, 8, 94⟩,
  ⟨1022, 660, 2, 8, 90⟩,
  ⟨1022, 672, 2, 8, 78⟩,
  ⟨1022, 674, 2, 8, 90⟩,
  ⟨1022, 676, 2, 8, 86⟩,
  ⟨1022, 680, 2, 8, 90⟩,
  ⟨1022, 682, 2, 8, 102⟩,
  ⟨1022, 704, 3, 5, 76⟩,
  ⟨1022, 706, 3, 6, 94⟩,
  ⟨1022, 708, 2, 8, 90⟩,
  ⟨1022, 712, 2, 8, 94⟩,
  ⟨1022, 714, 2, 8, 106⟩,
  ⟨1022, 720, 2, 8, 94⟩,
  ⟨1022, 722, 2, 8, 106⟩,
  ⟨1022, 724, 2, 8, 102⟩,
  ⟨1022, 768, 3, 5, 58⟩,
  ⟨1022, 770, 3, 5, 76⟩,
  ⟨1022, 772, 2, 8, 78⟩,
  ⟨1022, 776, 3, 6, 80⟩,
  ⟨1022, 778, 2, 8, 94⟩,
  ⟨1022, 784, 3, 6, 80⟩,
  ⟨1022, 786, 2, 8, 94⟩,
  ⟨1022, 788, 2, 8, 90⟩,
  ⟨1022, 800, 2, 8, 78⟩,
  ⟨1022, 802, 2, 8, 90⟩,
  ⟨1022, 804, 2, 8, 86⟩,
  ⟨1022, 808, 2, 8, 90⟩,
  ⟨1022, 810, 2, 8, 102⟩,
  ⟨1022, 832, 3, 5, 76⟩,
  ⟨1022, 834, 3, 6, 94⟩,
  ⟨1022, 836, 2, 8, 90⟩,
  ⟨1022, 840, 2, 8, 94⟩,
  ⟨1022, 842, 2, 8, 106⟩,
  ⟨1022, 848, 2, 8, 94⟩,
  ⟨1022, 850, 2, 8, 106⟩,
  ⟨1022, 852, 2, 8, 102⟩,
  ⟨1022, 896, 2, 8, 74⟩,
  ⟨1022, 898, 2, 8, 86⟩,
  ⟨1022, 900, 2, 8, 86⟩,
  ⟨1022, 904, 2, 8, 86⟩,
  ⟨1022, 906, 2, 8, 100⟩,
  ⟨1022, 912, 2, 8, 86⟩,
  ⟨1022, 914, 2, 8, 98⟩,
  ⟨1022, 916, 2, 10, 98⟩,
  ⟨1022, 928, 2, 8, 86⟩,
  ⟨1022, 930, 2, 8, 98⟩,
  ⟨1022, 932, 2, 10, 96⟩,
  ⟨1022, 936, 2, 10, 98⟩,
  ⟨1022, 938, 1, 10, 106⟩,
  ⟨1022, 960, 2, 8, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange1022J1Keys : erdos1011PriceS10A6L7EdgeRange1022J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1022J1Domain 1022 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1022J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1022J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1022J1 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 464 ≤ J ∧ J < 962)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1022J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1022J1Keys erdos1011PriceS10A6L7EdgeRange1022J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1022J1
