import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange981J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (837 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange981J1Table : List Erdos1011PriceWitness := [
  ⟨981, 837, 4, 10, 108⟩,
  ⟨981, 848, 4, 10, 104⟩,
  ⟨981, 852, 4, 10, 108⟩,
  ⟨981, 896, 4, 10, 94⟩,
  ⟨981, 897, 4, 10, 104⟩,
  ⟨981, 900, 4, 10, 104⟩,
  ⟨981, 901, 4, 10, 108⟩,
  ⟨981, 912, 4, 10, 104⟩,
  ⟨981, 916, 4, 10, 108⟩,
  ⟨981, 960, 2, 12, 96⟩,
  ⟨981, 961, 2, 12, 96⟩,
  ⟨981, 964, 2, 12, 98⟩,
  ⟨981, 965, 0, 12, 98⟩,
  ⟨981, 976, 2, 12, 96⟩,
  ⟨981, 980, 0, 12, 98⟩]

theorem erdos1011PriceS10A7L5EdgeRange981J1Keys : erdos1011PriceS10A7L5EdgeRange981J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange981J1Domain 981 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange981J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange981J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange981J1 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 837 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange981J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange981J1Keys erdos1011PriceS10A7L5EdgeRange981J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange981J1
