import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange427Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 8, 6, 54⟩,
  ⟨427, 2, 8, 6, 54⟩,
  ⟨427, 8, 8, 4, 52⟩,
  ⟨427, 9, 8, 6, 86⟩,
  ⟨427, 10, 8, 6, 86⟩,
  ⟨427, 32, 8, 8, 54⟩,
  ⟨427, 33, 8, 8, 88⟩,
  ⟨427, 34, 8, 8, 88⟩,
  ⟨427, 40, 8, 8, 86⟩,
  ⟨427, 41, 8, 8, 106⟩,
  ⟨427, 42, 8, 8, 106⟩,
  ⟨427, 128, 8, 8, 54⟩,
  ⟨427, 129, 8, 8, 88⟩,
  ⟨427, 130, 8, 8, 88⟩,
  ⟨427, 136, 8, 8, 86⟩,
  ⟨427, 137, 8, 8, 106⟩,
  ⟨427, 138, 8, 8, 106⟩,
  ⟨427, 160, 6, 10, 86⟩,
  ⟨427, 161, 6, 10, 102⟩,
  ⟨427, 162, 6, 10, 102⟩,
  ⟨427, 168, 6, 10, 102⟩,
  ⟨427, 169, 6, 10, 108⟩,
  ⟨427, 170, 6, 10, 108⟩,
  ⟨427, 256, 8, 8, 54⟩,
  ⟨427, 257, 8, 8, 88⟩,
  ⟨427, 258, 8, 8, 88⟩,
  ⟨427, 264, 8, 8, 86⟩,
  ⟨427, 265, 8, 8, 106⟩,
  ⟨427, 266, 8, 8, 106⟩,
  ⟨427, 288, 6, 10, 86⟩,
  ⟨427, 289, 6, 10, 102⟩,
  ⟨427, 290, 6, 10, 102⟩,
  ⟨427, 296, 6, 10, 102⟩,
  ⟨427, 297, 6, 10, 108⟩,
  ⟨427, 298, 6, 10, 108⟩,
  ⟨427, 384, 6, 10, 86⟩,
  ⟨427, 385, 6, 10, 102⟩,
  ⟨427, 386, 6, 10, 102⟩,
  ⟨427, 392, 6, 10, 102⟩,
  ⟨427, 393, 6, 10, 108⟩,
  ⟨427, 394, 6, 10, 108⟩,
  ⟨427, 416, 4, 12, 94⟩,
  ⟨427, 417, 4, 12, 92⟩,
  ⟨427, 418, 4, 12, 92⟩,
  ⟨427, 424, 4, 12, 100⟩,
  ⟨427, 425, 4, 12, 90⟩,
  ⟨427, 426, 4, 12, 90⟩,
  ⟨428, 4, 8, 8, 46⟩,
  ⟨428, 8, 8, 8, 46⟩,
  ⟨428, 32, 8, 8, 46⟩,
  ⟨428, 36, 8, 10, 72⟩,
  ⟨428, 40, 8, 10, 72⟩,
  ⟨428, 128, 8, 8, 46⟩,
  ⟨428, 132, 8, 10, 72⟩,
  ⟨428, 136, 8, 10, 72⟩,
  ⟨428, 160, 8, 10, 72⟩,
  ⟨428, 164, 8, 10, 86⟩,
  ⟨428, 168, 8, 10, 86⟩,
  ⟨428, 256, 8, 8, 46⟩,
  ⟨428, 260, 8, 10, 72⟩,
  ⟨428, 264, 8, 10, 72⟩,
  ⟨428, 288, 8, 10, 72⟩,
  ⟨428, 292, 8, 10, 86⟩,
  ⟨428, 296, 8, 10, 86⟩,
  ⟨428, 384, 8, 10, 72⟩,
  ⟨428, 388, 8, 10, 86⟩,
  ⟨428, 392, 8, 10, 86⟩,
  ⟨428, 416, 6, 12, 80⟩,
  ⟨428, 420, 6, 12, 76⟩,
  ⟨428, 424, 6, 12, 76⟩]

theorem erdos1011PriceS10A6L5StarRange427Keys : erdos1011PriceS10A6L5StarRange427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange427Domain 427 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange427Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 429) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange427Keys erdos1011PriceS10A6L5StarRange427Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange427
