import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1016J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (864 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange1016J1Table : List Erdos1011PriceWitness := [
  ⟨1016, 864, 3, 10, 88⟩,
  ⟨1016, 872, 2, 10, 94⟩,
  ⟨1016, 880, 2, 10, 94⟩,
  ⟨1016, 896, 4, 8, 78⟩,
  ⟨1016, 904, 4, 8, 90⟩,
  ⟨1016, 912, 4, 8, 90⟩,
  ⟨1016, 928, 3, 10, 88⟩,
  ⟨1016, 936, 2, 10, 94⟩,
  ⟨1016, 944, 2, 10, 94⟩,
  ⟨1016, 960, 3, 10, 88⟩,
  ⟨1016, 968, 2, 10, 94⟩,
  ⟨1016, 976, 2, 10, 94⟩,
  ⟨1016, 992, 0, 12, 80⟩,
  ⟨1016, 1000, 0, 12, 82⟩,
  ⟨1016, 1008, 0, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange1016J1Keys : erdos1011PriceS10A6L5StarRange1016J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1016J1Domain 1016 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1016J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1016J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1016J1 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1017) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 864 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1016J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1016J1Keys erdos1011PriceS10A6L5StarRange1016J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1016J1
