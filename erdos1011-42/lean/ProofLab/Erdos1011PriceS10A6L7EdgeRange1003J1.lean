import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1003J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (641 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1003J1Table : List Erdos1011PriceWitness := [
  ⟨1003, 641, 3, 8, 86⟩,
  ⟨1003, 642, 3, 7, 88⟩,
  ⟨1003, 648, 4, 6, 86⟩,
  ⟨1003, 649, 3, 8, 97⟩,
  ⟨1003, 650, 3, 7, 99⟩,
  ⟨1003, 672, 3, 7, 88⟩,
  ⟨1003, 673, 3, 8, 99⟩,
  ⟨1003, 674, 3, 7, 99⟩,
  ⟨1003, 680, 3, 7, 99⟩,
  ⟨1003, 681, 3, 9, 106⟩,
  ⟨1003, 682, 3, 8, 107⟩,
  ⟨1003, 704, 3, 8, 86⟩,
  ⟨1003, 706, 3, 8, 99⟩,
  ⟨1003, 712, 3, 8, 97⟩,
  ⟨1003, 714, 3, 9, 106⟩,
  ⟨1003, 768, 4, 6, 68⟩,
  ⟨1003, 769, 3, 8, 86⟩,
  ⟨1003, 770, 3, 7, 88⟩,
  ⟨1003, 776, 4, 6, 86⟩,
  ⟨1003, 777, 3, 8, 97⟩,
  ⟨1003, 778, 3, 7, 99⟩,
  ⟨1003, 800, 3, 7, 88⟩,
  ⟨1003, 801, 3, 8, 99⟩,
  ⟨1003, 802, 3, 7, 99⟩,
  ⟨1003, 808, 3, 7, 99⟩,
  ⟨1003, 809, 3, 9, 106⟩,
  ⟨1003, 810, 3, 8, 107⟩,
  ⟨1003, 832, 3, 8, 86⟩,
  ⟨1003, 834, 3, 8, 99⟩,
  ⟨1003, 840, 3, 8, 97⟩,
  ⟨1003, 842, 3, 9, 106⟩,
  ⟨1003, 896, 2, 8, 84⟩,
  ⟨1003, 897, 2, 10, 88⟩,
  ⟨1003, 898, 2, 10, 92⟩,
  ⟨1003, 904, 2, 8, 94⟩,
  ⟨1003, 905, 2, 10, 96⟩,
  ⟨1003, 906, 2, 10, 100⟩,
  ⟨1003, 928, 2, 10, 92⟩,
  ⟨1003, 929, 2, 10, 96⟩,
  ⟨1003, 930, 2, 10, 96⟩,
  ⟨1003, 936, 2, 10, 100⟩,
  ⟨1003, 937, 1, 10, 102⟩,
  ⟨1003, 938, 2, 10, 102⟩,
  ⟨1003, 960, 2, 10, 88⟩,
  ⟨1003, 962, 2, 10, 96⟩,
  ⟨1003, 968, 2, 10, 96⟩,
  ⟨1003, 970, 1, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange1003J1Keys : erdos1011PriceS10A6L7EdgeRange1003J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1003J1Domain 1003 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1003J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1003J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1003J1 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 641 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1003J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1003J1Keys erdos1011PriceS10A6L7EdgeRange1003J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1003J1
