import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange427Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 8, 6, 52⟩,
  ⟨427, 2, 8, 6, 52⟩,
  ⟨427, 8, 8, 4, 50⟩,
  ⟨427, 9, 8, 6, 82⟩,
  ⟨427, 10, 8, 6, 84⟩,
  ⟨427, 32, 8, 4, 50⟩,
  ⟨427, 33, 8, 6, 84⟩,
  ⟨427, 34, 8, 6, 82⟩,
  ⟨427, 40, 8, 6, 80⟩,
  ⟨427, 41, 8, 6, 100⟩,
  ⟨427, 42, 8, 6, 100⟩,
  ⟨427, 128, 8, 8, 52⟩,
  ⟨427, 129, 6, 8, 82⟩,
  ⟨427, 130, 6, 8, 82⟩,
  ⟨427, 136, 6, 8, 82⟩,
  ⟨427, 137, 6, 8, 96⟩,
  ⟨427, 138, 6, 8, 98⟩,
  ⟨427, 160, 6, 8, 82⟩,
  ⟨427, 161, 6, 8, 98⟩,
  ⟨427, 162, 6, 8, 96⟩,
  ⟨427, 168, 6, 8, 96⟩,
  ⟨427, 169, 6, 8, 102⟩,
  ⟨427, 170, 6, 8, 102⟩,
  ⟨427, 256, 8, 8, 52⟩,
  ⟨427, 257, 6, 8, 82⟩,
  ⟨427, 258, 6, 8, 82⟩,
  ⟨427, 264, 6, 8, 82⟩,
  ⟨427, 265, 6, 8, 96⟩,
  ⟨427, 266, 6, 8, 98⟩,
  ⟨427, 288, 6, 8, 82⟩,
  ⟨427, 289, 6, 8, 98⟩,
  ⟨427, 290, 6, 8, 96⟩,
  ⟨427, 296, 6, 8, 96⟩,
  ⟨427, 297, 6, 8, 102⟩,
  ⟨427, 298, 6, 8, 102⟩,
  ⟨427, 384, 6, 10, 74⟩,
  ⟨427, 385, 4, 10, 84⟩,
  ⟨427, 386, 4, 10, 84⟩,
  ⟨427, 392, 4, 10, 90⟩,
  ⟨427, 393, 4, 10, 88⟩,
  ⟨427, 394, 4, 10, 90⟩,
  ⟨427, 416, 4, 10, 90⟩,
  ⟨427, 417, 4, 10, 90⟩,
  ⟨427, 418, 4, 10, 88⟩,
  ⟨427, 424, 4, 10, 94⟩,
  ⟨427, 425, 4, 10, 88⟩,
  ⟨427, 426, 4, 10, 88⟩,
  ⟨428, 4, 8, 8, 44⟩,
  ⟨428, 8, 8, 6, 44⟩,
  ⟨428, 32, 8, 6, 42⟩,
  ⟨428, 36, 8, 8, 68⟩,
  ⟨428, 40, 8, 8, 68⟩,
  ⟨428, 128, 8, 8, 44⟩,
  ⟨428, 132, 8, 10, 70⟩,
  ⟨428, 136, 8, 8, 70⟩,
  ⟨428, 160, 8, 8, 68⟩,
  ⟨428, 164, 8, 10, 80⟩,
  ⟨428, 168, 8, 10, 80⟩,
  ⟨428, 256, 8, 8, 44⟩,
  ⟨428, 260, 8, 10, 70⟩,
  ⟨428, 264, 8, 8, 70⟩,
  ⟨428, 288, 8, 8, 68⟩,
  ⟨428, 292, 8, 10, 80⟩,
  ⟨428, 296, 8, 10, 80⟩,
  ⟨428, 384, 6, 10, 64⟩,
  ⟨428, 388, 6, 10, 74⟩,
  ⟨428, 392, 6, 10, 74⟩,
  ⟨428, 416, 6, 10, 74⟩,
  ⟨428, 420, 6, 10, 74⟩,
  ⟨428, 424, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange427Keys : erdos1011PriceS10A6L7EdgeRange427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange427Domain 427 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange427Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 429) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange427Keys erdos1011PriceS10A6L7EdgeRange427Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange427
