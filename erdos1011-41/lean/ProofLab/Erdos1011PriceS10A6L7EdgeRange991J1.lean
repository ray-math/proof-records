import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange991J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (464 ≤ J ∧ J < 962))
def erdos1011PriceS10A6L7EdgeRange991J1Table : List Erdos1011PriceWitness := [
  ⟨991, 464, 3, 6, 94⟩,
  ⟨991, 466, 2, 8, 106⟩,
  ⟨991, 468, 2, 8, 106⟩,
  ⟨991, 512, 3, 3, 34⟩,
  ⟨991, 513, 3, 5, 58⟩,
  ⟨991, 514, 3, 5, 58⟩,
  ⟨991, 516, 3, 5, 58⟩,
  ⟨991, 517, 3, 6, 80⟩,
  ⟨991, 520, 3, 5, 58⟩,
  ⟨991, 521, 3, 6, 80⟩,
  ⟨991, 522, 3, 6, 80⟩,
  ⟨991, 528, 3, 3, 56⟩,
  ⟨991, 529, 3, 5, 76⟩,
  ⟨991, 530, 3, 5, 76⟩,
  ⟨991, 532, 3, 5, 76⟩,
  ⟨991, 533, 3, 7, 94⟩,
  ⟨991, 576, 3, 3, 56⟩,
  ⟨991, 578, 3, 5, 76⟩,
  ⟨991, 580, 3, 5, 76⟩,
  ⟨991, 584, 3, 5, 76⟩,
  ⟨991, 586, 3, 7, 94⟩,
  ⟨991, 592, 3, 5, 76⟩,
  ⟨991, 594, 3, 6, 93⟩,
  ⟨991, 596, 3, 6, 93⟩,
  ⟨991, 640, 3, 5, 58⟩,
  ⟨991, 641, 2, 8, 78⟩,
  ⟨991, 642, 3, 6, 80⟩,
  ⟨991, 644, 3, 6, 80⟩,
  ⟨991, 645, 2, 8, 90⟩,
  ⟨991, 648, 2, 8, 78⟩,
  ⟨991, 649, 2, 8, 86⟩,
  ⟨991, 650, 2, 8, 90⟩,
  ⟨991, 656, 3, 5, 76⟩,
  ⟨991, 657, 2, 8, 90⟩,
  ⟨991, 658, 2, 8, 94⟩,
  ⟨991, 660, 2, 8, 94⟩,
  ⟨991, 661, 2, 8, 102⟩,
  ⟨991, 704, 3, 5, 76⟩,
  ⟨991, 706, 2, 8, 94⟩,
  ⟨991, 708, 2, 8, 94⟩,
  ⟨991, 712, 2, 8, 90⟩,
  ⟨991, 714, 2, 8, 102⟩,
  ⟨991, 720, 3, 6, 94⟩,
  ⟨991, 722, 2, 8, 106⟩,
  ⟨991, 724, 2, 8, 106⟩,
  ⟨991, 768, 3, 5, 58⟩,
  ⟨991, 769, 2, 8, 78⟩,
  ⟨991, 770, 3, 6, 80⟩,
  ⟨991, 772, 3, 6, 80⟩,
  ⟨991, 773, 2, 8, 90⟩,
  ⟨991, 776, 2, 8, 78⟩,
  ⟨991, 777, 2, 8, 86⟩,
  ⟨991, 778, 2, 8, 90⟩,
  ⟨991, 784, 3, 5, 76⟩,
  ⟨991, 785, 2, 8, 90⟩,
  ⟨991, 786, 2, 8, 94⟩,
  ⟨991, 788, 2, 8, 94⟩,
  ⟨991, 789, 2, 8, 102⟩,
  ⟨991, 832, 3, 5, 76⟩,
  ⟨991, 834, 2, 8, 94⟩,
  ⟨991, 836, 2, 8, 94⟩,
  ⟨991, 840, 2, 8, 90⟩,
  ⟨991, 842, 2, 8, 102⟩,
  ⟨991, 848, 3, 6, 94⟩,
  ⟨991, 850, 2, 8, 106⟩,
  ⟨991, 852, 2, 8, 106⟩,
  ⟨991, 896, 2, 8, 74⟩,
  ⟨991, 897, 2, 8, 86⟩,
  ⟨991, 898, 2, 8, 86⟩,
  ⟨991, 900, 2, 8, 86⟩,
  ⟨991, 901, 2, 10, 98⟩,
  ⟨991, 904, 2, 8, 86⟩,
  ⟨991, 905, 2, 10, 96⟩,
  ⟨991, 906, 2, 10, 98⟩,
  ⟨991, 912, 2, 8, 86⟩,
  ⟨991, 913, 2, 8, 98⟩,
  ⟨991, 914, 2, 8, 98⟩,
  ⟨991, 916, 2, 8, 100⟩,
  ⟨991, 917, 1, 10, 106⟩,
  ⟨991, 960, 2, 8, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange991J1Keys : erdos1011PriceS10A6L7EdgeRange991J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange991J1Domain 991 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange991J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange991J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange991J1 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 464 ≤ J ∧ J < 962)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange991J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange991J1Keys erdos1011PriceS10A6L7EdgeRange991J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange991J1
