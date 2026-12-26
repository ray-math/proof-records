import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1021J3Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (961 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange1021J3Table : List Erdos1011PriceWitness := [
  ⟨1021, 961, 2, 10, 100⟩,
  ⟨1021, 964, 2, 10, 100⟩,
  ⟨1021, 965, 2, 10, 108⟩,
  ⟨1021, 968, 2, 10, 98⟩,
  ⟨1021, 969, 2, 10, 106⟩,
  ⟨1021, 976, 2, 10, 98⟩,
  ⟨1021, 980, 2, 10, 106⟩,
  ⟨1021, 992, 0, 12, 88⟩,
  ⟨1021, 993, 0, 12, 90⟩,
  ⟨1021, 996, 0, 12, 90⟩,
  ⟨1021, 1000, 0, 12, 90⟩,
  ⟨1021, 1008, 0, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange1021J3Keys : erdos1011PriceS10A6L5StarRange1021J3Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1021J3Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1021J3Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1021J3Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1021J3 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 961 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1021J3Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1021J3Keys erdos1011PriceS10A6L5StarRange1021J3Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1021J3
