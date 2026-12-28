import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange469Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange469Table : List Erdos1011PriceWitness := [
  ⟨469, 1, 8, 6, 54⟩,
  ⟨469, 4, 8, 4, 52⟩,
  ⟨469, 5, 8, 6, 86⟩,
  ⟨469, 16, 8, 6, 54⟩,
  ⟨469, 20, 8, 6, 86⟩,
  ⟨469, 64, 8, 8, 54⟩,
  ⟨469, 65, 8, 8, 88⟩,
  ⟨469, 68, 8, 8, 86⟩,
  ⟨469, 69, 8, 8, 106⟩,
  ⟨469, 80, 8, 8, 88⟩,
  ⟨469, 84, 8, 8, 106⟩,
  ⟨469, 128, 8, 8, 54⟩,
  ⟨469, 129, 8, 8, 88⟩,
  ⟨469, 132, 8, 8, 86⟩,
  ⟨469, 133, 8, 8, 106⟩,
  ⟨469, 144, 8, 8, 88⟩,
  ⟨469, 148, 8, 8, 106⟩,
  ⟨469, 192, 6, 10, 86⟩,
  ⟨469, 193, 6, 10, 102⟩,
  ⟨469, 196, 6, 10, 102⟩,
  ⟨469, 197, 6, 10, 108⟩,
  ⟨469, 208, 6, 10, 102⟩,
  ⟨469, 212, 6, 10, 108⟩,
  ⟨469, 256, 8, 8, 54⟩,
  ⟨469, 257, 8, 8, 88⟩,
  ⟨469, 260, 8, 8, 86⟩,
  ⟨469, 261, 8, 8, 106⟩,
  ⟨469, 272, 8, 8, 88⟩,
  ⟨469, 276, 8, 8, 106⟩,
  ⟨469, 320, 6, 10, 86⟩,
  ⟨469, 321, 6, 10, 102⟩,
  ⟨469, 324, 6, 10, 102⟩,
  ⟨469, 325, 6, 10, 108⟩,
  ⟨469, 336, 6, 10, 102⟩,
  ⟨469, 340, 6, 10, 108⟩,
  ⟨469, 384, 6, 10, 86⟩,
  ⟨469, 385, 6, 10, 102⟩,
  ⟨469, 388, 6, 10, 102⟩,
  ⟨469, 389, 6, 10, 108⟩,
  ⟨469, 400, 6, 10, 102⟩,
  ⟨469, 404, 6, 10, 108⟩,
  ⟨469, 448, 4, 12, 94⟩,
  ⟨469, 449, 4, 12, 92⟩,
  ⟨469, 452, 4, 12, 100⟩,
  ⟨469, 453, 4, 12, 90⟩,
  ⟨469, 464, 4, 12, 92⟩,
  ⟨469, 468, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange469Keys : erdos1011PriceS10A6L5StarRange469Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange469Domain 469 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange469Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange469Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange469 {R J : Nat}
    (hR : 469 ≤ R ∧ R < 470) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange469Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange469Keys erdos1011PriceS10A6L5StarRange469Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange469
