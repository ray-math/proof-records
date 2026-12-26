import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange973J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (837 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange973J1Table : List Erdos1011PriceWitness := [
  ⟨973, 837, 4, 10, 108⟩,
  ⟨973, 840, 4, 10, 104⟩,
  ⟨973, 841, 4, 10, 108⟩,
  ⟨973, 896, 4, 10, 94⟩,
  ⟨973, 897, 4, 10, 104⟩,
  ⟨973, 900, 4, 10, 104⟩,
  ⟨973, 901, 4, 10, 108⟩,
  ⟨973, 904, 4, 10, 104⟩,
  ⟨973, 905, 4, 10, 108⟩,
  ⟨973, 960, 2, 12, 94⟩,
  ⟨973, 961, 0, 12, 92⟩,
  ⟨973, 964, 0, 12, 92⟩,
  ⟨973, 965, 0, 12, 88⟩,
  ⟨973, 968, 0, 12, 92⟩,
  ⟨973, 969, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange973J1Keys : erdos1011PriceS10A6L5StarRange973J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange973J1Domain 973 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange973J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange973J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange973J1 {R J : Nat}
    (hR : 973 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 837 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange973J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange973J1Keys erdos1011PriceS10A6L5StarRange973J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange973J1
