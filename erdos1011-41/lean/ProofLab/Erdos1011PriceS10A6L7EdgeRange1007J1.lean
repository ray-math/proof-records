import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1007J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (452 ≤ J ∧ J < 937))
def erdos1011PriceS10A6L7EdgeRange1007J1Table : List Erdos1011PriceWitness := [
  ⟨1007, 452, 2, 8, 86⟩,
  ⟨1007, 456, 2, 8, 90⟩,
  ⟨1007, 458, 2, 8, 102⟩,
  ⟨1007, 512, 3, 3, 34⟩,
  ⟨1007, 513, 3, 5, 58⟩,
  ⟨1007, 514, 3, 5, 58⟩,
  ⟨1007, 516, 3, 5, 58⟩,
  ⟨1007, 517, 3, 6, 80⟩,
  ⟨1007, 520, 3, 3, 56⟩,
  ⟨1007, 521, 3, 5, 76⟩,
  ⟨1007, 522, 3, 5, 76⟩,
  ⟨1007, 544, 3, 3, 56⟩,
  ⟨1007, 545, 3, 5, 76⟩,
  ⟨1007, 546, 3, 5, 76⟩,
  ⟨1007, 548, 3, 5, 76⟩,
  ⟨1007, 549, 3, 7, 94⟩,
  ⟨1007, 552, 3, 5, 76⟩,
  ⟨1007, 553, 3, 6, 93⟩,
  ⟨1007, 554, 3, 6, 93⟩,
  ⟨1007, 576, 3, 5, 58⟩,
  ⟨1007, 578, 3, 6, 80⟩,
  ⟨1007, 580, 3, 6, 80⟩,
  ⟨1007, 584, 3, 5, 76⟩,
  ⟨1007, 586, 3, 7, 94⟩,
  ⟨1007, 640, 3, 5, 58⟩,
  ⟨1007, 641, 3, 6, 80⟩,
  ⟨1007, 642, 3, 6, 80⟩,
  ⟨1007, 644, 2, 8, 78⟩,
  ⟨1007, 645, 2, 8, 90⟩,
  ⟨1007, 648, 3, 5, 76⟩,
  ⟨1007, 649, 2, 8, 94⟩,
  ⟨1007, 650, 2, 8, 94⟩,
  ⟨1007, 672, 3, 5, 76⟩,
  ⟨1007, 673, 2, 8, 94⟩,
  ⟨1007, 674, 2, 8, 94⟩,
  ⟨1007, 676, 2, 8, 90⟩,
  ⟨1007, 677, 2, 8, 102⟩,
  ⟨1007, 680, 3, 6, 94⟩,
  ⟨1007, 681, 2, 8, 106⟩,
  ⟨1007, 682, 2, 8, 106⟩,
  ⟨1007, 704, 2, 8, 78⟩,
  ⟨1007, 706, 2, 8, 90⟩,
  ⟨1007, 708, 2, 8, 86⟩,
  ⟨1007, 712, 2, 8, 90⟩,
  ⟨1007, 714, 2, 8, 102⟩,
  ⟨1007, 768, 3, 5, 58⟩,
  ⟨1007, 769, 3, 6, 80⟩,
  ⟨1007, 770, 3, 6, 80⟩,
  ⟨1007, 772, 2, 8, 78⟩,
  ⟨1007, 773, 2, 8, 90⟩,
  ⟨1007, 776, 3, 5, 76⟩,
  ⟨1007, 777, 2, 8, 94⟩,
  ⟨1007, 778, 2, 8, 94⟩,
  ⟨1007, 800, 3, 5, 76⟩,
  ⟨1007, 801, 2, 8, 94⟩,
  ⟨1007, 802, 2, 8, 94⟩,
  ⟨1007, 804, 2, 8, 90⟩,
  ⟨1007, 805, 2, 8, 102⟩,
  ⟨1007, 808, 3, 6, 94⟩,
  ⟨1007, 809, 2, 8, 106⟩,
  ⟨1007, 810, 2, 8, 106⟩,
  ⟨1007, 832, 2, 8, 78⟩,
  ⟨1007, 834, 2, 8, 90⟩,
  ⟨1007, 836, 2, 8, 86⟩,
  ⟨1007, 840, 2, 8, 90⟩,
  ⟨1007, 842, 2, 8, 102⟩,
  ⟨1007, 896, 2, 8, 74⟩,
  ⟨1007, 897, 2, 8, 86⟩,
  ⟨1007, 898, 2, 8, 86⟩,
  ⟨1007, 900, 2, 8, 86⟩,
  ⟨1007, 901, 2, 10, 98⟩,
  ⟨1007, 904, 2, 8, 86⟩,
  ⟨1007, 905, 2, 8, 98⟩,
  ⟨1007, 906, 2, 8, 100⟩,
  ⟨1007, 928, 2, 8, 86⟩,
  ⟨1007, 929, 2, 8, 100⟩,
  ⟨1007, 930, 2, 8, 98⟩,
  ⟨1007, 932, 2, 8, 98⟩,
  ⟨1007, 933, 1, 10, 106⟩,
  ⟨1007, 936, 2, 8, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange1007J1Keys : erdos1011PriceS10A6L7EdgeRange1007J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1007J1Domain 1007 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1007J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1007J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1007J1 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 452 ≤ J ∧ J < 937)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1007J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1007J1Keys erdos1011PriceS10A6L7EdgeRange1007J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1007J1
