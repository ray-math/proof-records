import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange501J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (421 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange501J1Table : List Erdos1011PriceWitness := [
  ⟨501, 421, 4, 10, 108⟩,
  ⟨501, 432, 4, 10, 104⟩,
  ⟨501, 436, 4, 10, 108⟩,
  ⟨501, 448, 4, 10, 94⟩,
  ⟨501, 449, 4, 10, 104⟩,
  ⟨501, 452, 4, 10, 104⟩,
  ⟨501, 453, 4, 10, 108⟩,
  ⟨501, 464, 4, 10, 104⟩,
  ⟨501, 468, 4, 10, 108⟩,
  ⟨501, 480, 2, 12, 94⟩,
  ⟨501, 481, 0, 12, 92⟩,
  ⟨501, 484, 0, 12, 92⟩,
  ⟨501, 485, 0, 12, 88⟩,
  ⟨501, 496, 0, 12, 92⟩,
  ⟨501, 500, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange501J1Keys : erdos1011PriceS10A6L5StarRange501J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange501J1Domain 501 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange501J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange501J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange501J1 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 421 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange501J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange501J1Keys erdos1011PriceS10A6L5StarRange501J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange501J1
