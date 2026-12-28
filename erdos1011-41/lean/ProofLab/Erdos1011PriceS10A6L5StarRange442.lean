import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange442Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange442Table : List Erdos1011PriceWitness := [
  ⟨442, 2, 8, 4, 52⟩,
  ⟨442, 8, 8, 6, 54⟩,
  ⟨442, 10, 8, 6, 86⟩,
  ⟨442, 16, 8, 6, 54⟩,
  ⟨442, 18, 8, 6, 86⟩,
  ⟨442, 32, 8, 8, 54⟩,
  ⟨442, 34, 8, 8, 86⟩,
  ⟨442, 40, 8, 8, 88⟩,
  ⟨442, 42, 8, 8, 106⟩,
  ⟨442, 48, 8, 8, 88⟩,
  ⟨442, 50, 8, 8, 106⟩,
  ⟨442, 128, 8, 8, 54⟩,
  ⟨442, 130, 8, 8, 86⟩,
  ⟨442, 136, 8, 8, 88⟩,
  ⟨442, 138, 8, 8, 106⟩,
  ⟨442, 144, 8, 8, 88⟩,
  ⟨442, 146, 8, 8, 106⟩,
  ⟨442, 160, 6, 10, 86⟩,
  ⟨442, 162, 6, 10, 102⟩,
  ⟨442, 168, 6, 10, 102⟩,
  ⟨442, 170, 6, 10, 108⟩,
  ⟨442, 176, 6, 10, 102⟩,
  ⟨442, 178, 6, 10, 108⟩,
  ⟨442, 256, 8, 8, 54⟩,
  ⟨442, 258, 8, 8, 86⟩,
  ⟨442, 264, 8, 8, 88⟩,
  ⟨442, 266, 8, 8, 106⟩,
  ⟨442, 272, 8, 8, 88⟩,
  ⟨442, 274, 8, 8, 106⟩,
  ⟨442, 288, 6, 10, 86⟩,
  ⟨442, 290, 6, 10, 102⟩,
  ⟨442, 296, 6, 10, 102⟩,
  ⟨442, 298, 6, 10, 108⟩,
  ⟨442, 304, 6, 10, 102⟩,
  ⟨442, 306, 6, 10, 108⟩,
  ⟨442, 384, 6, 10, 86⟩,
  ⟨442, 386, 6, 10, 102⟩,
  ⟨442, 392, 6, 10, 102⟩,
  ⟨442, 394, 6, 10, 108⟩,
  ⟨442, 400, 6, 10, 102⟩,
  ⟨442, 402, 6, 10, 108⟩,
  ⟨442, 416, 4, 12, 94⟩,
  ⟨442, 418, 4, 12, 100⟩,
  ⟨442, 424, 4, 12, 92⟩,
  ⟨442, 426, 4, 12, 90⟩,
  ⟨442, 432, 4, 12, 92⟩,
  ⟨442, 434, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange442Keys : erdos1011PriceS10A6L5StarRange442Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange442Domain 442 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange442Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange442Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange442 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 443) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange442Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange442Keys erdos1011PriceS10A6L5StarRange442Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange442
