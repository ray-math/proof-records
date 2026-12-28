import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange959J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (424 ≤ J ∧ J < 929))
def erdos1011PriceS10A6L7EdgeRange959J1Table : List Erdos1011PriceWitness := [
  ⟨959, 424, 2, 8, 94⟩,
  ⟨959, 425, 2, 8, 106⟩,
  ⟨959, 426, 2, 8, 102⟩,
  ⟨959, 512, 3, 3, 34⟩,
  ⟨959, 513, 3, 3, 56⟩,
  ⟨959, 514, 3, 5, 58⟩,
  ⟨959, 516, 3, 5, 58⟩,
  ⟨959, 517, 3, 5, 76⟩,
  ⟨959, 520, 3, 5, 58⟩,
  ⟨959, 521, 3, 5, 76⟩,
  ⟨959, 522, 3, 6, 80⟩,
  ⟨959, 528, 3, 5, 58⟩,
  ⟨959, 529, 3, 5, 76⟩,
  ⟨959, 530, 3, 6, 80⟩,
  ⟨959, 532, 3, 6, 80⟩,
  ⟨959, 533, 3, 7, 94⟩,
  ⟨959, 544, 3, 3, 56⟩,
  ⟨959, 545, 3, 5, 76⟩,
  ⟨959, 546, 3, 5, 76⟩,
  ⟨959, 548, 3, 5, 76⟩,
  ⟨959, 549, 3, 6, 93⟩,
  ⟨959, 552, 3, 5, 76⟩,
  ⟨959, 553, 3, 6, 93⟩,
  ⟨959, 554, 3, 7, 94⟩,
  ⟨959, 640, 3, 5, 58⟩,
  ⟨959, 641, 3, 5, 76⟩,
  ⟨959, 642, 2, 8, 78⟩,
  ⟨959, 644, 3, 6, 80⟩,
  ⟨959, 645, 2, 8, 94⟩,
  ⟨959, 648, 3, 6, 80⟩,
  ⟨959, 649, 2, 8, 94⟩,
  ⟨959, 650, 2, 8, 90⟩,
  ⟨959, 656, 2, 8, 78⟩,
  ⟨959, 657, 2, 8, 90⟩,
  ⟨959, 658, 2, 8, 86⟩,
  ⟨959, 660, 2, 8, 90⟩,
  ⟨959, 661, 2, 8, 102⟩,
  ⟨959, 672, 3, 5, 76⟩,
  ⟨959, 673, 3, 6, 94⟩,
  ⟨959, 674, 2, 8, 90⟩,
  ⟨959, 676, 2, 8, 94⟩,
  ⟨959, 677, 2, 8, 106⟩,
  ⟨959, 680, 2, 8, 94⟩,
  ⟨959, 681, 2, 8, 106⟩,
  ⟨959, 682, 2, 8, 102⟩,
  ⟨959, 768, 3, 5, 58⟩,
  ⟨959, 769, 3, 5, 76⟩,
  ⟨959, 770, 2, 8, 78⟩,
  ⟨959, 772, 3, 6, 80⟩,
  ⟨959, 773, 2, 8, 94⟩,
  ⟨959, 776, 3, 6, 80⟩,
  ⟨959, 777, 2, 8, 94⟩,
  ⟨959, 778, 2, 8, 90⟩,
  ⟨959, 784, 2, 8, 78⟩,
  ⟨959, 785, 2, 8, 90⟩,
  ⟨959, 786, 2, 8, 86⟩,
  ⟨959, 788, 2, 8, 90⟩,
  ⟨959, 789, 2, 8, 102⟩,
  ⟨959, 800, 3, 5, 76⟩,
  ⟨959, 801, 3, 6, 94⟩,
  ⟨959, 802, 2, 8, 90⟩,
  ⟨959, 804, 2, 8, 94⟩,
  ⟨959, 805, 2, 8, 106⟩,
  ⟨959, 808, 2, 8, 94⟩,
  ⟨959, 809, 2, 8, 106⟩,
  ⟨959, 810, 2, 8, 102⟩,
  ⟨959, 896, 2, 8, 74⟩,
  ⟨959, 897, 2, 8, 86⟩,
  ⟨959, 898, 2, 8, 86⟩,
  ⟨959, 900, 2, 8, 86⟩,
  ⟨959, 901, 2, 8, 100⟩,
  ⟨959, 904, 2, 8, 86⟩,
  ⟨959, 905, 2, 8, 98⟩,
  ⟨959, 906, 2, 10, 98⟩,
  ⟨959, 912, 2, 8, 86⟩,
  ⟨959, 913, 2, 8, 98⟩,
  ⟨959, 914, 2, 10, 96⟩,
  ⟨959, 916, 2, 10, 98⟩,
  ⟨959, 917, 1, 10, 106⟩,
  ⟨959, 928, 2, 8, 86⟩]

theorem erdos1011PriceS10A6L7EdgeRange959J1Keys : erdos1011PriceS10A6L7EdgeRange959J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange959J1Domain 959 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange959J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange959J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange959J1 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 424 ≤ J ∧ J < 929)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange959J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange959J1Keys erdos1011PriceS10A6L7EdgeRange959J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange959J1
