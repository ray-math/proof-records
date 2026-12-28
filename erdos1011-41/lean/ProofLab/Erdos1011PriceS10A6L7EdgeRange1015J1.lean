import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1015J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (464 ≤ J ∧ J < 933))
def erdos1011PriceS10A6L7EdgeRange1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 464, 2, 8, 94⟩,
  ⟨1015, 466, 2, 8, 102⟩,
  ⟨1015, 468, 2, 8, 106⟩,
  ⟨1015, 512, 3, 3, 34⟩,
  ⟨1015, 513, 3, 5, 58⟩,
  ⟨1015, 514, 3, 5, 58⟩,
  ⟨1015, 516, 3, 3, 56⟩,
  ⟨1015, 517, 3, 5, 76⟩,
  ⟨1015, 528, 3, 3, 56⟩,
  ⟨1015, 529, 3, 5, 76⟩,
  ⟨1015, 530, 3, 5, 76⟩,
  ⟨1015, 532, 3, 5, 76⟩,
  ⟨1015, 533, 3, 6, 93⟩,
  ⟨1015, 544, 3, 5, 58⟩,
  ⟨1015, 545, 3, 6, 80⟩,
  ⟨1015, 546, 3, 6, 80⟩,
  ⟨1015, 548, 3, 5, 76⟩,
  ⟨1015, 549, 3, 7, 94⟩,
  ⟨1015, 576, 3, 5, 58⟩,
  ⟨1015, 578, 3, 6, 80⟩,
  ⟨1015, 580, 3, 5, 76⟩,
  ⟨1015, 592, 3, 5, 76⟩,
  ⟨1015, 594, 3, 7, 94⟩,
  ⟨1015, 596, 3, 6, 93⟩,
  ⟨1015, 640, 3, 5, 58⟩,
  ⟨1015, 641, 3, 6, 80⟩,
  ⟨1015, 642, 2, 8, 78⟩,
  ⟨1015, 644, 3, 5, 76⟩,
  ⟨1015, 645, 2, 8, 94⟩,
  ⟨1015, 656, 3, 5, 76⟩,
  ⟨1015, 657, 2, 8, 94⟩,
  ⟨1015, 658, 2, 8, 90⟩,
  ⟨1015, 660, 3, 6, 94⟩,
  ⟨1015, 661, 2, 8, 106⟩,
  ⟨1015, 672, 2, 8, 78⟩,
  ⟨1015, 673, 2, 8, 90⟩,
  ⟨1015, 674, 2, 8, 86⟩,
  ⟨1015, 676, 2, 8, 90⟩,
  ⟨1015, 677, 2, 8, 102⟩,
  ⟨1015, 704, 3, 6, 80⟩,
  ⟨1015, 706, 2, 8, 90⟩,
  ⟨1015, 708, 2, 8, 94⟩,
  ⟨1015, 720, 2, 8, 94⟩,
  ⟨1015, 722, 2, 8, 102⟩,
  ⟨1015, 724, 2, 8, 106⟩,
  ⟨1015, 768, 3, 5, 58⟩,
  ⟨1015, 769, 3, 6, 80⟩,
  ⟨1015, 770, 2, 8, 78⟩,
  ⟨1015, 772, 3, 5, 76⟩,
  ⟨1015, 773, 2, 8, 94⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 785, 2, 8, 94⟩,
  ⟨1015, 786, 2, 8, 90⟩,
  ⟨1015, 788, 3, 6, 94⟩,
  ⟨1015, 789, 2, 8, 106⟩,
  ⟨1015, 800, 2, 8, 78⟩,
  ⟨1015, 801, 2, 8, 90⟩,
  ⟨1015, 802, 2, 8, 86⟩,
  ⟨1015, 804, 2, 8, 90⟩,
  ⟨1015, 805, 2, 8, 102⟩,
  ⟨1015, 832, 3, 6, 80⟩,
  ⟨1015, 834, 2, 8, 90⟩,
  ⟨1015, 836, 2, 8, 94⟩,
  ⟨1015, 848, 2, 8, 94⟩,
  ⟨1015, 850, 2, 8, 102⟩,
  ⟨1015, 852, 2, 8, 106⟩,
  ⟨1015, 896, 2, 8, 74⟩,
  ⟨1015, 897, 2, 8, 86⟩,
  ⟨1015, 898, 2, 8, 86⟩,
  ⟨1015, 900, 2, 8, 86⟩,
  ⟨1015, 901, 2, 8, 100⟩,
  ⟨1015, 912, 2, 8, 86⟩,
  ⟨1015, 913, 2, 8, 98⟩,
  ⟨1015, 914, 2, 8, 98⟩,
  ⟨1015, 916, 2, 8, 100⟩,
  ⟨1015, 917, 1, 10, 107⟩,
  ⟨1015, 928, 2, 8, 86⟩,
  ⟨1015, 929, 2, 10, 98⟩,
  ⟨1015, 930, 2, 10, 96⟩,
  ⟨1015, 932, 2, 8, 98⟩]

theorem erdos1011PriceS10A6L7EdgeRange1015J1Keys : erdos1011PriceS10A6L7EdgeRange1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1015J1Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 464 ≤ J ∧ J < 933)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1015J1Keys erdos1011PriceS10A6L7EdgeRange1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1015J1
