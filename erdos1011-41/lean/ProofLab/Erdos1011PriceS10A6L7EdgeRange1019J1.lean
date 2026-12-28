import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1019J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (458 ≤ J ∧ J < 938))
def erdos1011PriceS10A6L7EdgeRange1019J1Table : List Erdos1011PriceWitness := [
  ⟨1019, 458, 2, 8, 106⟩,
  ⟨1019, 464, 2, 8, 90⟩,
  ⟨1019, 466, 2, 8, 102⟩,
  ⟨1019, 512, 3, 3, 34⟩,
  ⟨1019, 513, 3, 5, 58⟩,
  ⟨1019, 514, 3, 3, 56⟩,
  ⟨1019, 520, 3, 3, 56⟩,
  ⟨1019, 521, 3, 5, 76⟩,
  ⟨1019, 522, 3, 5, 76⟩,
  ⟨1019, 528, 3, 5, 58⟩,
  ⟨1019, 529, 3, 6, 80⟩,
  ⟨1019, 530, 3, 5, 76⟩,
  ⟨1019, 544, 3, 5, 58⟩,
  ⟨1019, 545, 3, 6, 80⟩,
  ⟨1019, 546, 3, 5, 76⟩,
  ⟨1019, 552, 3, 5, 76⟩,
  ⟨1019, 553, 3, 7, 94⟩,
  ⟨1019, 554, 3, 6, 93⟩,
  ⟨1019, 576, 3, 5, 58⟩,
  ⟨1019, 578, 3, 5, 76⟩,
  ⟨1019, 584, 3, 5, 76⟩,
  ⟨1019, 586, 3, 6, 93⟩,
  ⟨1019, 592, 3, 6, 80⟩,
  ⟨1019, 594, 3, 7, 94⟩,
  ⟨1019, 640, 3, 5, 58⟩,
  ⟨1019, 641, 2, 8, 78⟩,
  ⟨1019, 642, 3, 5, 76⟩,
  ⟨1019, 648, 3, 5, 76⟩,
  ⟨1019, 649, 2, 8, 90⟩,
  ⟨1019, 650, 3, 6, 94⟩,
  ⟨1019, 656, 2, 8, 78⟩,
  ⟨1019, 657, 2, 8, 86⟩,
  ⟨1019, 658, 2, 8, 90⟩,
  ⟨1019, 672, 3, 6, 80⟩,
  ⟨1019, 673, 2, 8, 90⟩,
  ⟨1019, 674, 2, 8, 94⟩,
  ⟨1019, 680, 2, 8, 94⟩,
  ⟨1019, 681, 2, 8, 102⟩,
  ⟨1019, 682, 2, 8, 106⟩,
  ⟨1019, 704, 3, 6, 80⟩,
  ⟨1019, 706, 2, 8, 94⟩,
  ⟨1019, 712, 2, 8, 94⟩,
  ⟨1019, 714, 2, 8, 106⟩,
  ⟨1019, 720, 2, 8, 90⟩,
  ⟨1019, 722, 2, 8, 102⟩,
  ⟨1019, 768, 3, 5, 58⟩,
  ⟨1019, 769, 2, 8, 78⟩,
  ⟨1019, 770, 3, 5, 76⟩,
  ⟨1019, 776, 3, 5, 76⟩,
  ⟨1019, 777, 2, 8, 90⟩,
  ⟨1019, 778, 3, 6, 94⟩,
  ⟨1019, 784, 2, 8, 78⟩,
  ⟨1019, 785, 2, 8, 86⟩,
  ⟨1019, 786, 2, 8, 90⟩,
  ⟨1019, 800, 3, 6, 80⟩,
  ⟨1019, 801, 2, 8, 90⟩,
  ⟨1019, 802, 2, 8, 94⟩,
  ⟨1019, 808, 2, 8, 94⟩,
  ⟨1019, 809, 2, 8, 102⟩,
  ⟨1019, 810, 2, 8, 106⟩,
  ⟨1019, 832, 3, 6, 80⟩,
  ⟨1019, 834, 2, 8, 94⟩,
  ⟨1019, 840, 2, 8, 94⟩,
  ⟨1019, 842, 2, 8, 106⟩,
  ⟨1019, 848, 2, 8, 90⟩,
  ⟨1019, 850, 2, 8, 102⟩,
  ⟨1019, 896, 2, 8, 74⟩,
  ⟨1019, 897, 2, 8, 86⟩,
  ⟨1019, 898, 2, 8, 86⟩,
  ⟨1019, 904, 2, 8, 86⟩,
  ⟨1019, 905, 2, 8, 98⟩,
  ⟨1019, 906, 2, 8, 100⟩,
  ⟨1019, 912, 2, 8, 86⟩,
  ⟨1019, 913, 2, 10, 96⟩,
  ⟨1019, 914, 2, 8, 98⟩,
  ⟨1019, 928, 2, 8, 86⟩,
  ⟨1019, 929, 2, 10, 98⟩,
  ⟨1019, 930, 2, 8, 98⟩,
  ⟨1019, 936, 2, 8, 100⟩,
  ⟨1019, 937, 1, 10, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange1019J1Keys : erdos1011PriceS10A6L7EdgeRange1019J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1019J1Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1019J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1019J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1019J1 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 458 ≤ J ∧ J < 938)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1019J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1019J1Keys erdos1011PriceS10A6L7EdgeRange1019J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1019J1
