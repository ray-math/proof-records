import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange981J1Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (836 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange981J1Table : List Erdos1011PriceWitness := [
  ⟨981, 836, 4, 8, 96⟩,
  ⟨981, 848, 4, 8, 98⟩,
  ⟨981, 852, 4, 8, 100⟩,
  ⟨981, 896, 2, 10, 80⟩,
  ⟨981, 897, 2, 10, 82⟩,
  ⟨981, 900, 2, 10, 86⟩,
  ⟨981, 901, 2, 10, 88⟩,
  ⟨981, 912, 2, 10, 86⟩,
  ⟨981, 913, 2, 10, 84⟩,
  ⟨981, 916, 2, 10, 88⟩,
  ⟨981, 917, 0, 12, 88⟩,
  ⟨981, 960, 2, 10, 82⟩,
  ⟨981, 964, 2, 10, 84⟩,
  ⟨981, 976, 2, 10, 88⟩,
  ⟨981, 980, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange981J1Keys : erdos1011PriceS10A6L7EdgeRange981J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange981J1Domain 981 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange981J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange981J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange981J1 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 836 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange981J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange981J1Keys erdos1011PriceS10A6L7EdgeRange981J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange981J1
