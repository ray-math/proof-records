import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange749J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (677 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange749J1Table : List Erdos1011PriceWitness := [
  ⟨749, 677, 4, 10, 108⟩,
  ⟨749, 680, 4, 10, 104⟩,
  ⟨749, 681, 4, 10, 108⟩,
  ⟨749, 704, 4, 10, 94⟩,
  ⟨749, 705, 4, 10, 104⟩,
  ⟨749, 708, 4, 10, 104⟩,
  ⟨749, 709, 4, 10, 108⟩,
  ⟨749, 712, 4, 10, 104⟩,
  ⟨749, 713, 4, 10, 108⟩,
  ⟨749, 736, 2, 12, 94⟩,
  ⟨749, 737, 0, 12, 92⟩,
  ⟨749, 740, 0, 12, 92⟩,
  ⟨749, 741, 0, 12, 88⟩,
  ⟨749, 744, 0, 12, 92⟩,
  ⟨749, 745, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange749J1Keys : erdos1011PriceS10A6L5StarRange749J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange749J1Domain 749 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange749J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange749J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange749J1 {R J : Nat}
    (hR : 749 ≤ R ∧ R < 750) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 677 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange749J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange749J1Keys erdos1011PriceS10A6L5StarRange749J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange749J1
