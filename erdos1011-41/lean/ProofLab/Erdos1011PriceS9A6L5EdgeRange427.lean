import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange427Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 6, 4, 42⟩,
  ⟨427, 2, 6, 4, 42⟩,
  ⟨427, 8, 6, 2, 40⟩,
  ⟨427, 9, 6, 4, 66⟩,
  ⟨427, 10, 6, 4, 66⟩,
  ⟨427, 32, 6, 6, 42⟩,
  ⟨427, 33, 6, 6, 68⟩,
  ⟨427, 34, 6, 6, 68⟩,
  ⟨427, 40, 6, 6, 66⟩,
  ⟨427, 41, 5, 6, 82⟩,
  ⟨427, 42, 5, 6, 82⟩,
  ⟨427, 128, 6, 6, 42⟩,
  ⟨427, 129, 6, 6, 68⟩,
  ⟨427, 130, 6, 6, 68⟩,
  ⟨427, 136, 6, 6, 66⟩,
  ⟨427, 137, 5, 6, 82⟩,
  ⟨427, 138, 5, 6, 82⟩,
  ⟨427, 160, 4, 8, 64⟩,
  ⟨427, 161, 4, 8, 76⟩,
  ⟨427, 162, 4, 8, 76⟩,
  ⟨427, 168, 4, 8, 76⟩,
  ⟨427, 169, 4, 8, 82⟩,
  ⟨427, 170, 4, 8, 82⟩,
  ⟨427, 256, 6, 6, 42⟩,
  ⟨427, 257, 6, 6, 68⟩,
  ⟨427, 258, 6, 6, 68⟩,
  ⟨427, 264, 6, 6, 66⟩,
  ⟨427, 265, 5, 6, 82⟩,
  ⟨427, 266, 5, 6, 82⟩,
  ⟨427, 288, 4, 8, 64⟩,
  ⟨427, 289, 4, 8, 76⟩,
  ⟨427, 290, 4, 8, 76⟩,
  ⟨427, 296, 4, 8, 76⟩,
  ⟨427, 297, 4, 8, 82⟩,
  ⟨427, 298, 4, 8, 82⟩,
  ⟨427, 384, 4, 8, 64⟩,
  ⟨427, 385, 4, 8, 76⟩,
  ⟨427, 386, 4, 8, 76⟩,
  ⟨427, 392, 4, 8, 76⟩,
  ⟨427, 393, 4, 8, 82⟩,
  ⟨427, 394, 4, 8, 82⟩,
  ⟨427, 416, 3, 10, 70⟩,
  ⟨427, 417, 2, 10, 72⟩,
  ⟨427, 418, 2, 10, 72⟩,
  ⟨427, 424, 2, 10, 74⟩,
  ⟨427, 425, 2, 10, 74⟩,
  ⟨427, 426, 2, 10, 74⟩,
  ⟨428, 4, 6, 6, 36⟩,
  ⟨428, 8, 6, 6, 36⟩,
  ⟨428, 32, 6, 6, 36⟩,
  ⟨428, 36, 6, 8, 56⟩,
  ⟨428, 40, 6, 8, 56⟩,
  ⟨428, 128, 6, 6, 36⟩,
  ⟨428, 132, 6, 8, 56⟩,
  ⟨428, 136, 6, 8, 56⟩,
  ⟨428, 160, 6, 8, 56⟩,
  ⟨428, 164, 6, 8, 68⟩,
  ⟨428, 168, 6, 8, 68⟩,
  ⟨428, 256, 6, 6, 36⟩,
  ⟨428, 260, 6, 8, 56⟩,
  ⟨428, 264, 6, 8, 56⟩,
  ⟨428, 288, 6, 8, 56⟩,
  ⟨428, 292, 6, 8, 68⟩,
  ⟨428, 296, 6, 8, 68⟩,
  ⟨428, 384, 6, 8, 56⟩,
  ⟨428, 388, 6, 8, 68⟩,
  ⟨428, 392, 6, 8, 68⟩,
  ⟨428, 416, 4, 10, 64⟩,
  ⟨428, 420, 4, 10, 66⟩,
  ⟨428, 424, 4, 10, 66⟩]

theorem erdos1011PriceS9A6L5EdgeRange427Keys : erdos1011PriceS9A6L5EdgeRange427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange427Domain 427 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange427Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 429) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange427Keys erdos1011PriceS9A6L5EdgeRange427Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange427
