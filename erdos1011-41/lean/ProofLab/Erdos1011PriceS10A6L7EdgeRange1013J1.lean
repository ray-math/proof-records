import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1013J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1013J1Table : List Erdos1011PriceWitness := [
  ⟨1013, 641, 3, 7, 88⟩,
  ⟨1013, 644, 4, 6, 86⟩,
  ⟨1013, 645, 3, 7, 99⟩,
  ⟨1013, 656, 3, 7, 88⟩,
  ⟨1013, 657, 3, 7, 99⟩,
  ⟨1013, 660, 3, 7, 99⟩,
  ⟨1013, 661, 3, 8, 107⟩,
  ⟨1013, 672, 3, 8, 86⟩,
  ⟨1013, 673, 3, 8, 99⟩,
  ⟨1013, 676, 3, 8, 97⟩,
  ⟨1013, 677, 3, 9, 106⟩,
  ⟨1013, 704, 3, 8, 86⟩,
  ⟨1013, 708, 3, 8, 97⟩,
  ⟨1013, 720, 3, 8, 99⟩,
  ⟨1013, 724, 3, 9, 106⟩,
  ⟨1013, 768, 4, 6, 68⟩,
  ⟨1013, 769, 3, 7, 88⟩,
  ⟨1013, 772, 4, 6, 86⟩,
  ⟨1013, 773, 3, 7, 99⟩,
  ⟨1013, 784, 3, 7, 88⟩,
  ⟨1013, 785, 3, 7, 99⟩,
  ⟨1013, 788, 3, 7, 99⟩,
  ⟨1013, 789, 3, 8, 107⟩,
  ⟨1013, 800, 3, 8, 86⟩,
  ⟨1013, 801, 3, 8, 99⟩,
  ⟨1013, 804, 3, 8, 97⟩,
  ⟨1013, 805, 3, 9, 106⟩,
  ⟨1013, 832, 3, 8, 86⟩,
  ⟨1013, 836, 3, 8, 97⟩,
  ⟨1013, 848, 3, 8, 99⟩,
  ⟨1013, 852, 3, 9, 106⟩,
  ⟨1013, 896, 2, 8, 84⟩,
  ⟨1013, 897, 2, 10, 92⟩,
  ⟨1013, 900, 2, 8, 94⟩,
  ⟨1013, 901, 2, 10, 100⟩,
  ⟨1013, 912, 2, 10, 92⟩,
  ⟨1013, 913, 2, 10, 96⟩,
  ⟨1013, 916, 2, 10, 100⟩,
  ⟨1013, 917, 2, 10, 102⟩,
  ⟨1013, 928, 2, 10, 88⟩,
  ⟨1013, 929, 2, 10, 96⟩,
  ⟨1013, 932, 2, 10, 96⟩,
  ⟨1013, 933, 1, 10, 102⟩,
  ⟨1013, 960, 2, 10, 88⟩,
  ⟨1013, 964, 2, 10, 96⟩,
  ⟨1013, 976, 2, 10, 96⟩,
  ⟨1013, 980, 1, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange1013J1Keys : erdos1011PriceS10A6L7EdgeRange1013J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1013J1Domain 1013 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1013J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1013J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1013J1Keys erdos1011PriceS10A6L7EdgeRange1013J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1013J1
