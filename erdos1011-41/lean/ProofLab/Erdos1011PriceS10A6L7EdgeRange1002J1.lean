import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1002J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (834 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange1002J1Table : List Erdos1011PriceWitness := [
  ⟨1002, 834, 4, 8, 98⟩,
  ⟨1002, 840, 4, 8, 96⟩,
  ⟨1002, 842, 4, 8, 100⟩,
  ⟨1002, 896, 2, 10, 80⟩,
  ⟨1002, 898, 2, 10, 86⟩,
  ⟨1002, 904, 2, 10, 86⟩,
  ⟨1002, 906, 2, 10, 88⟩,
  ⟨1002, 928, 2, 10, 82⟩,
  ⟨1002, 930, 2, 10, 84⟩,
  ⟨1002, 936, 2, 10, 88⟩,
  ⟨1002, 938, 0, 12, 88⟩,
  ⟨1002, 960, 2, 10, 82⟩,
  ⟨1002, 962, 2, 10, 88⟩,
  ⟨1002, 968, 2, 10, 84⟩,
  ⟨1002, 970, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange1002J1Keys : erdos1011PriceS10A6L7EdgeRange1002J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1002J1Domain 1002 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1002J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1002J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1002J1 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 834 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1002J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1002J1Keys erdos1011PriceS10A6L7EdgeRange1002J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1002J1
