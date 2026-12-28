import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange506J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (426 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange506J1Table : List Erdos1011PriceWitness := [
  ⟨506, 426, 4, 10, 108⟩,
  ⟨506, 432, 4, 10, 104⟩,
  ⟨506, 434, 4, 10, 108⟩,
  ⟨506, 448, 4, 10, 94⟩,
  ⟨506, 450, 4, 10, 104⟩,
  ⟨506, 456, 4, 10, 104⟩,
  ⟨506, 458, 4, 10, 108⟩,
  ⟨506, 464, 4, 10, 104⟩,
  ⟨506, 466, 4, 10, 108⟩,
  ⟨506, 480, 2, 12, 94⟩,
  ⟨506, 482, 0, 12, 92⟩,
  ⟨506, 488, 0, 12, 92⟩,
  ⟨506, 490, 0, 12, 88⟩,
  ⟨506, 496, 0, 12, 92⟩,
  ⟨506, 498, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange506J1Keys : erdos1011PriceS10A6L5StarRange506J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange506J1Domain 506 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange506J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange506J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange506J1 {R J : Nat}
    (hR : 506 ≤ R ∧ R < 507) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 426 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange506J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange506J1Keys erdos1011PriceS10A6L5StarRange506J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange506J1
