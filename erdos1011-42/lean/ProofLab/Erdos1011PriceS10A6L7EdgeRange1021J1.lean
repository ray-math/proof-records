import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1021J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (456 ≤ J ∧ J < 936))
def erdos1011PriceS10A6L7EdgeRange1021J1Table : List Erdos1011PriceWitness := [
  ⟨1021, 456, 2, 8, 86⟩,
  ⟨1021, 464, 2, 8, 90⟩,
  ⟨1021, 468, 2, 8, 102⟩,
  ⟨1021, 512, 3, 3, 34⟩,
  ⟨1021, 513, 3, 3, 56⟩,
  ⟨1021, 516, 3, 3, 56⟩,
  ⟨1021, 517, 3, 5, 76⟩,
  ⟨1021, 520, 3, 5, 58⟩,
  ⟨1021, 521, 3, 5, 76⟩,
  ⟨1021, 528, 3, 5, 58⟩,
  ⟨1021, 529, 3, 5, 76⟩,
  ⟨1021, 532, 3, 5, 76⟩,
  ⟨1021, 533, 3, 6, 93⟩,
  ⟨1021, 544, 3, 5, 58⟩,
  ⟨1021, 545, 3, 5, 76⟩,
  ⟨1021, 548, 3, 5, 76⟩,
  ⟨1021, 549, 3, 6, 93⟩,
  ⟨1021, 552, 3, 6, 80⟩,
  ⟨1021, 553, 3, 7, 94⟩,
  ⟨1021, 576, 3, 5, 58⟩,
  ⟨1021, 580, 3, 5, 76⟩,
  ⟨1021, 584, 3, 6, 80⟩,
  ⟨1021, 592, 3, 6, 80⟩,
  ⟨1021, 596, 3, 7, 94⟩,
  ⟨1021, 640, 3, 5, 58⟩,
  ⟨1021, 641, 3, 5, 76⟩,
  ⟨1021, 644, 3, 5, 76⟩,
  ⟨1021, 645, 3, 6, 94⟩,
  ⟨1021, 648, 2, 8, 78⟩,
  ⟨1021, 649, 2, 8, 90⟩,
  ⟨1021, 656, 3, 6, 80⟩,
  ⟨1021, 657, 2, 8, 94⟩,
  ⟨1021, 660, 2, 8, 94⟩,
  ⟨1021, 661, 2, 8, 106⟩,
  ⟨1021, 672, 3, 6, 80⟩,
  ⟨1021, 673, 2, 8, 94⟩,
  ⟨1021, 676, 2, 8, 94⟩,
  ⟨1021, 677, 2, 8, 106⟩,
  ⟨1021, 680, 2, 8, 90⟩,
  ⟨1021, 681, 2, 8, 102⟩,
  ⟨1021, 704, 2, 8, 78⟩,
  ⟨1021, 708, 2, 8, 90⟩,
  ⟨1021, 712, 2, 8, 86⟩,
  ⟨1021, 720, 2, 8, 90⟩,
  ⟨1021, 724, 2, 8, 102⟩,
  ⟨1021, 768, 3, 5, 58⟩,
  ⟨1021, 769, 3, 5, 76⟩,
  ⟨1021, 772, 3, 5, 76⟩,
  ⟨1021, 773, 3, 6, 94⟩,
  ⟨1021, 776, 2, 8, 78⟩,
  ⟨1021, 777, 2, 8, 90⟩,
  ⟨1021, 784, 3, 6, 80⟩,
  ⟨1021, 785, 2, 8, 94⟩,
  ⟨1021, 788, 2, 8, 94⟩,
  ⟨1021, 789, 2, 8, 106⟩,
  ⟨1021, 800, 3, 6, 80⟩,
  ⟨1021, 801, 2, 8, 94⟩,
  ⟨1021, 804, 2, 8, 94⟩,
  ⟨1021, 805, 2, 8, 106⟩,
  ⟨1021, 808, 2, 8, 90⟩,
  ⟨1021, 809, 2, 8, 102⟩,
  ⟨1021, 832, 2, 8, 78⟩,
  ⟨1021, 836, 2, 8, 90⟩,
  ⟨1021, 840, 2, 8, 86⟩,
  ⟨1021, 848, 2, 8, 90⟩,
  ⟨1021, 852, 2, 8, 102⟩,
  ⟨1021, 896, 2, 8, 74⟩,
  ⟨1021, 897, 2, 8, 86⟩,
  ⟨1021, 900, 2, 8, 86⟩,
  ⟨1021, 901, 2, 8, 100⟩,
  ⟨1021, 904, 2, 8, 86⟩,
  ⟨1021, 905, 2, 8, 98⟩,
  ⟨1021, 912, 2, 8, 86⟩,
  ⟨1021, 913, 2, 8, 98⟩,
  ⟨1021, 916, 2, 8, 100⟩,
  ⟨1021, 917, 1, 10, 107⟩,
  ⟨1021, 928, 2, 8, 86⟩,
  ⟨1021, 929, 2, 8, 100⟩,
  ⟨1021, 932, 2, 8, 98⟩,
  ⟨1021, 933, 1, 10, 107⟩]

theorem erdos1011PriceS10A6L7EdgeRange1021J1Keys : erdos1011PriceS10A6L7EdgeRange1021J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1021J1Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1021J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1021J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1021J1 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 456 ≤ J ∧ J < 936)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1021J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1021J1Keys erdos1011PriceS10A6L7EdgeRange1021J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1021J1
