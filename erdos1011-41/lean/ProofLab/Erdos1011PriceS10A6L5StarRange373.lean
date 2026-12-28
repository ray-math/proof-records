import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange373Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange373Table : List Erdos1011PriceWitness := [
  ⟨373, 1, 8, 6, 54⟩,
  ⟨373, 4, 8, 4, 52⟩,
  ⟨373, 5, 8, 6, 86⟩,
  ⟨373, 16, 8, 6, 54⟩,
  ⟨373, 20, 8, 6, 86⟩,
  ⟨373, 32, 8, 8, 54⟩,
  ⟨373, 33, 8, 8, 88⟩,
  ⟨373, 36, 8, 8, 86⟩,
  ⟨373, 37, 8, 8, 106⟩,
  ⟨373, 48, 8, 8, 88⟩,
  ⟨373, 52, 8, 8, 106⟩,
  ⟨373, 64, 8, 8, 54⟩,
  ⟨373, 65, 8, 8, 88⟩,
  ⟨373, 68, 8, 8, 86⟩,
  ⟨373, 69, 8, 8, 106⟩,
  ⟨373, 80, 8, 8, 88⟩,
  ⟨373, 84, 8, 8, 106⟩,
  ⟨373, 96, 6, 10, 86⟩,
  ⟨373, 97, 6, 10, 102⟩,
  ⟨373, 100, 6, 10, 102⟩,
  ⟨373, 101, 6, 10, 108⟩,
  ⟨373, 112, 6, 10, 102⟩,
  ⟨373, 116, 6, 10, 108⟩,
  ⟨373, 256, 8, 8, 54⟩,
  ⟨373, 257, 8, 8, 88⟩,
  ⟨373, 260, 8, 8, 86⟩,
  ⟨373, 261, 8, 8, 106⟩,
  ⟨373, 272, 8, 8, 88⟩,
  ⟨373, 276, 8, 8, 106⟩,
  ⟨373, 288, 6, 10, 86⟩,
  ⟨373, 289, 6, 10, 102⟩,
  ⟨373, 292, 6, 10, 102⟩,
  ⟨373, 293, 6, 10, 108⟩,
  ⟨373, 304, 6, 10, 102⟩,
  ⟨373, 308, 6, 10, 108⟩,
  ⟨373, 320, 6, 10, 86⟩,
  ⟨373, 321, 6, 10, 102⟩,
  ⟨373, 324, 6, 10, 102⟩,
  ⟨373, 325, 6, 10, 108⟩,
  ⟨373, 336, 6, 10, 102⟩,
  ⟨373, 340, 6, 10, 108⟩,
  ⟨373, 352, 4, 12, 94⟩,
  ⟨373, 353, 4, 12, 92⟩,
  ⟨373, 356, 4, 12, 100⟩,
  ⟨373, 357, 4, 12, 90⟩,
  ⟨373, 368, 4, 12, 92⟩,
  ⟨373, 372, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange373Keys : erdos1011PriceS10A6L5StarRange373Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange373Domain 373 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange373Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange373Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange373 {R J : Nat}
    (hR : 373 ≤ R ∧ R < 374) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange373Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange373Keys erdos1011PriceS10A6L5StarRange373Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange373
