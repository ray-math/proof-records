import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange378Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange378Table : List Erdos1011PriceWitness := [
  ⟨378, 2, 8, 4, 52⟩,
  ⟨378, 8, 8, 6, 54⟩,
  ⟨378, 10, 8, 6, 86⟩,
  ⟨378, 16, 8, 6, 54⟩,
  ⟨378, 18, 8, 6, 86⟩,
  ⟨378, 32, 8, 8, 54⟩,
  ⟨378, 34, 8, 8, 86⟩,
  ⟨378, 40, 8, 8, 88⟩,
  ⟨378, 42, 8, 8, 106⟩,
  ⟨378, 48, 8, 8, 88⟩,
  ⟨378, 50, 8, 8, 106⟩,
  ⟨378, 64, 8, 8, 54⟩,
  ⟨378, 66, 8, 8, 86⟩,
  ⟨378, 72, 8, 8, 88⟩,
  ⟨378, 74, 8, 8, 106⟩,
  ⟨378, 80, 8, 8, 88⟩,
  ⟨378, 82, 8, 8, 106⟩,
  ⟨378, 96, 6, 10, 86⟩,
  ⟨378, 98, 6, 10, 102⟩,
  ⟨378, 104, 6, 10, 102⟩,
  ⟨378, 106, 6, 10, 108⟩,
  ⟨378, 112, 6, 10, 102⟩,
  ⟨378, 114, 6, 10, 108⟩,
  ⟨378, 256, 8, 8, 54⟩,
  ⟨378, 258, 8, 8, 86⟩,
  ⟨378, 264, 8, 8, 88⟩,
  ⟨378, 266, 8, 8, 106⟩,
  ⟨378, 272, 8, 8, 88⟩,
  ⟨378, 274, 8, 8, 106⟩,
  ⟨378, 288, 6, 10, 86⟩,
  ⟨378, 290, 6, 10, 102⟩,
  ⟨378, 296, 6, 10, 102⟩,
  ⟨378, 298, 6, 10, 108⟩,
  ⟨378, 304, 6, 10, 102⟩,
  ⟨378, 306, 6, 10, 108⟩,
  ⟨378, 320, 6, 10, 86⟩,
  ⟨378, 322, 6, 10, 102⟩,
  ⟨378, 328, 6, 10, 102⟩,
  ⟨378, 330, 6, 10, 108⟩,
  ⟨378, 336, 6, 10, 102⟩,
  ⟨378, 338, 6, 10, 108⟩,
  ⟨378, 352, 4, 12, 94⟩,
  ⟨378, 354, 4, 12, 100⟩,
  ⟨378, 360, 4, 12, 92⟩,
  ⟨378, 362, 4, 12, 90⟩,
  ⟨378, 368, 4, 12, 92⟩,
  ⟨378, 370, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange378Keys : erdos1011PriceS10A6L5StarRange378Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange378Domain 378 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange378Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange378Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange378 {R J : Nat}
    (hR : 378 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange378Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange378Keys erdos1011PriceS10A6L5StarRange378Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange378
