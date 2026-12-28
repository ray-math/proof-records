import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange502J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (432 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange502J1Table : List Erdos1011PriceWitness := [
  ⟨502, 432, 4, 10, 104⟩,
  ⟨502, 434, 4, 10, 108⟩,
  ⟨502, 436, 4, 10, 108⟩,
  ⟨502, 448, 4, 10, 94⟩,
  ⟨502, 450, 4, 10, 104⟩,
  ⟨502, 452, 4, 10, 104⟩,
  ⟨502, 464, 4, 10, 104⟩,
  ⟨502, 466, 4, 10, 108⟩,
  ⟨502, 468, 4, 10, 108⟩,
  ⟨502, 480, 2, 12, 94⟩,
  ⟨502, 482, 0, 12, 92⟩,
  ⟨502, 484, 0, 12, 92⟩,
  ⟨502, 496, 0, 12, 92⟩,
  ⟨502, 498, 0, 12, 88⟩,
  ⟨502, 500, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange502J1Keys : erdos1011PriceS10A6L5StarRange502J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange502J1Domain 502 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange502J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange502J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange502J1 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 432 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange502J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange502J1Keys erdos1011PriceS10A6L5StarRange502J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange502J1
