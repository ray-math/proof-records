import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange457Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange457Table : List Erdos1011PriceWitness := [
  ⟨457, 1, 10, 6, 48⟩,
  ⟨457, 8, 10, 6, 48⟩,
  ⟨457, 9, 8, 8, 76⟩,
  ⟨457, 64, 8, 10, 50⟩,
  ⟨457, 65, 8, 10, 76⟩,
  ⟨457, 72, 8, 10, 76⟩,
  ⟨457, 73, 8, 10, 86⟩,
  ⟨457, 128, 8, 10, 50⟩,
  ⟨457, 129, 8, 10, 76⟩,
  ⟨457, 136, 8, 10, 76⟩,
  ⟨457, 137, 8, 10, 86⟩,
  ⟨457, 192, 8, 10, 76⟩,
  ⟨457, 193, 8, 10, 88⟩,
  ⟨457, 200, 8, 10, 88⟩,
  ⟨457, 201, 8, 12, 84⟩,
  ⟨457, 256, 8, 10, 50⟩,
  ⟨457, 257, 8, 10, 76⟩,
  ⟨457, 264, 8, 10, 76⟩,
  ⟨457, 265, 8, 10, 86⟩,
  ⟨457, 320, 8, 10, 76⟩,
  ⟨457, 321, 8, 10, 88⟩,
  ⟨457, 328, 8, 10, 88⟩,
  ⟨457, 329, 8, 12, 84⟩,
  ⟨457, 384, 8, 10, 76⟩,
  ⟨457, 385, 8, 10, 88⟩,
  ⟨457, 392, 8, 10, 88⟩,
  ⟨457, 393, 8, 12, 84⟩,
  ⟨457, 448, 6, 12, 76⟩,
  ⟨457, 449, 4, 12, 74⟩,
  ⟨457, 456, 4, 12, 74⟩,
  ⟨457, 457, 0, 12, 60⟩,
  ⟨458, 2, 10, 6, 48⟩,
  ⟨458, 8, 10, 6, 48⟩,
  ⟨458, 10, 8, 8, 76⟩,
  ⟨458, 64, 8, 10, 50⟩,
  ⟨458, 66, 8, 10, 76⟩,
  ⟨458, 72, 8, 10, 76⟩,
  ⟨458, 74, 8, 10, 86⟩,
  ⟨458, 128, 8, 10, 50⟩,
  ⟨458, 130, 8, 10, 76⟩,
  ⟨458, 136, 8, 10, 76⟩,
  ⟨458, 138, 8, 10, 86⟩,
  ⟨458, 192, 8, 10, 76⟩,
  ⟨458, 194, 8, 10, 88⟩,
  ⟨458, 200, 8, 10, 88⟩,
  ⟨458, 202, 8, 12, 84⟩,
  ⟨458, 256, 8, 10, 50⟩,
  ⟨458, 258, 8, 10, 76⟩,
  ⟨458, 264, 8, 10, 76⟩,
  ⟨458, 266, 8, 10, 86⟩,
  ⟨458, 320, 8, 10, 76⟩,
  ⟨458, 322, 8, 10, 88⟩,
  ⟨458, 328, 8, 10, 88⟩,
  ⟨458, 330, 8, 12, 84⟩,
  ⟨458, 384, 8, 10, 76⟩,
  ⟨458, 386, 8, 10, 88⟩,
  ⟨458, 392, 8, 10, 88⟩,
  ⟨458, 394, 8, 12, 84⟩,
  ⟨458, 448, 6, 12, 76⟩,
  ⟨458, 450, 4, 12, 74⟩,
  ⟨458, 456, 4, 12, 74⟩,
  ⟨458, 458, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange457Keys : erdos1011PriceS10A6L5StarRange457Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange457Domain 457 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange457Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange457Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange457 {R J : Nat}
    (hR : 457 ≤ R ∧ R < 459) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange457Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange457Keys erdos1011PriceS10A6L5StarRange457Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange457
