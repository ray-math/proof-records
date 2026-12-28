import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1018J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (642 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1018J1Table : List Erdos1011PriceWitness := [
  ⟨1018, 642, 4, 6, 86⟩,
  ⟨1018, 648, 3, 7, 88⟩,
  ⟨1018, 650, 3, 7, 99⟩,
  ⟨1018, 656, 3, 8, 86⟩,
  ⟨1018, 658, 3, 8, 97⟩,
  ⟨1018, 672, 3, 8, 86⟩,
  ⟨1018, 674, 3, 8, 97⟩,
  ⟨1018, 680, 3, 8, 99⟩,
  ⟨1018, 682, 3, 9, 106⟩,
  ⟨1018, 704, 3, 7, 88⟩,
  ⟨1018, 706, 3, 7, 99⟩,
  ⟨1018, 712, 3, 7, 99⟩,
  ⟨1018, 714, 3, 8, 107⟩,
  ⟨1018, 720, 3, 8, 99⟩,
  ⟨1018, 722, 3, 9, 106⟩,
  ⟨1018, 768, 4, 6, 68⟩,
  ⟨1018, 770, 4, 6, 86⟩,
  ⟨1018, 776, 3, 7, 88⟩,
  ⟨1018, 778, 3, 7, 99⟩,
  ⟨1018, 784, 3, 8, 86⟩,
  ⟨1018, 786, 3, 8, 97⟩,
  ⟨1018, 800, 3, 8, 86⟩,
  ⟨1018, 802, 3, 8, 97⟩,
  ⟨1018, 808, 3, 8, 99⟩,
  ⟨1018, 810, 3, 9, 106⟩,
  ⟨1018, 832, 3, 7, 88⟩,
  ⟨1018, 834, 3, 7, 99⟩,
  ⟨1018, 840, 3, 7, 99⟩,
  ⟨1018, 842, 3, 8, 107⟩,
  ⟨1018, 848, 3, 8, 99⟩,
  ⟨1018, 850, 3, 9, 106⟩,
  ⟨1018, 896, 2, 8, 84⟩,
  ⟨1018, 898, 2, 8, 94⟩,
  ⟨1018, 904, 2, 10, 92⟩,
  ⟨1018, 906, 2, 10, 100⟩,
  ⟨1018, 912, 2, 10, 88⟩,
  ⟨1018, 914, 2, 10, 96⟩,
  ⟨1018, 928, 2, 10, 88⟩,
  ⟨1018, 930, 2, 10, 96⟩,
  ⟨1018, 936, 2, 10, 96⟩,
  ⟨1018, 938, 1, 10, 102⟩,
  ⟨1018, 960, 2, 10, 92⟩,
  ⟨1018, 962, 2, 10, 100⟩,
  ⟨1018, 968, 2, 10, 96⟩,
  ⟨1018, 970, 2, 10, 102⟩,
  ⟨1018, 976, 2, 10, 96⟩,
  ⟨1018, 978, 1, 10, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange1018J1Keys : erdos1011PriceS10A6L7EdgeRange1018J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1018J1Domain 1018 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1018J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1018J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1018J1 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 642 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1018J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1018J1Keys erdos1011PriceS10A6L7EdgeRange1018J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1018J1
