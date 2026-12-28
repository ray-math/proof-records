import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1006J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (674 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1006J1Table : List Erdos1011PriceWitness := [
  ⟨1006, 674, 3, 7, 94⟩,
  ⟨1006, 676, 3, 8, 94⟩,
  ⟨1006, 680, 3, 8, 97⟩,
  ⟨1006, 682, 3, 8, 104⟩,
  ⟨1006, 704, 3, 7, 83⟩,
  ⟨1006, 706, 3, 8, 97⟩,
  ⟨1006, 708, 3, 8, 94⟩,
  ⟨1006, 712, 3, 7, 94⟩,
  ⟨1006, 714, 3, 8, 104⟩,
  ⟨1006, 768, 4, 6, 66⟩,
  ⟨1006, 770, 3, 7, 83⟩,
  ⟨1006, 772, 3, 8, 81⟩,
  ⟨1006, 776, 3, 7, 83⟩,
  ⟨1006, 778, 3, 7, 94⟩,
  ⟨1006, 800, 3, 7, 83⟩,
  ⟨1006, 802, 3, 7, 94⟩,
  ⟨1006, 804, 3, 8, 94⟩,
  ⟨1006, 808, 3, 8, 97⟩,
  ⟨1006, 810, 3, 8, 104⟩,
  ⟨1006, 832, 3, 7, 83⟩,
  ⟨1006, 834, 3, 8, 97⟩,
  ⟨1006, 836, 3, 8, 94⟩,
  ⟨1006, 840, 3, 7, 94⟩,
  ⟨1006, 842, 3, 8, 104⟩,
  ⟨1006, 896, 3, 8, 81⟩,
  ⟨1006, 898, 2, 8, 92⟩,
  ⟨1006, 900, 2, 10, 86⟩,
  ⟨1006, 904, 2, 8, 92⟩,
  ⟨1006, 906, 2, 10, 96⟩,
  ⟨1006, 928, 2, 10, 90⟩,
  ⟨1006, 930, 2, 10, 94⟩,
  ⟨1006, 932, 2, 10, 92⟩,
  ⟨1006, 936, 2, 10, 98⟩,
  ⟨1006, 938, 2, 10, 100⟩,
  ⟨1006, 960, 2, 10, 90⟩,
  ⟨1006, 962, 2, 10, 98⟩,
  ⟨1006, 964, 2, 10, 92⟩,
  ⟨1006, 968, 2, 10, 94⟩,
  ⟨1006, 970, 2, 10, 100⟩]

theorem erdos1011PriceS10A6L7EdgeRange1006J1Keys : erdos1011PriceS10A6L7EdgeRange1006J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1006J1Domain 1006 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1006J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1006J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1006J1 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 674 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1006J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1006J1Keys erdos1011PriceS10A6L7EdgeRange1006J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1006J1
