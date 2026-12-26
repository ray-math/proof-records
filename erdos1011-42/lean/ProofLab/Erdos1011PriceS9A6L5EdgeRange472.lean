import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange472Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange472Table : List Erdos1011PriceWitness := [
  ⟨472, 8, 6, 6, 36⟩,
  ⟨472, 16, 6, 6, 36⟩,
  ⟨472, 64, 6, 6, 36⟩,
  ⟨472, 72, 6, 8, 56⟩,
  ⟨472, 80, 6, 8, 56⟩,
  ⟨472, 128, 6, 6, 36⟩,
  ⟨472, 136, 6, 8, 56⟩,
  ⟨472, 144, 6, 8, 56⟩,
  ⟨472, 192, 6, 8, 56⟩,
  ⟨472, 200, 6, 8, 68⟩,
  ⟨472, 208, 6, 8, 68⟩,
  ⟨472, 256, 6, 6, 36⟩,
  ⟨472, 264, 6, 8, 56⟩,
  ⟨472, 272, 6, 8, 56⟩,
  ⟨472, 320, 6, 8, 56⟩,
  ⟨472, 328, 6, 8, 68⟩,
  ⟨472, 336, 6, 8, 68⟩,
  ⟨472, 384, 6, 8, 56⟩,
  ⟨472, 392, 6, 8, 68⟩,
  ⟨472, 400, 6, 8, 68⟩,
  ⟨472, 448, 4, 10, 64⟩,
  ⟨472, 456, 4, 10, 66⟩,
  ⟨472, 464, 4, 10, 66⟩,
  ⟨473, 1, 6, 4, 36⟩,
  ⟨473, 8, 6, 4, 36⟩,
  ⟨473, 9, 4, 6, 60⟩,
  ⟨473, 16, 6, 6, 36⟩,
  ⟨473, 64, 6, 6, 36⟩,
  ⟨473, 65, 4, 6, 60⟩,
  ⟨473, 72, 4, 6, 60⟩,
  ⟨473, 73, 4, 6, 72⟩,
  ⟨473, 80, 4, 6, 60⟩,
  ⟨473, 128, 6, 6, 36⟩,
  ⟨473, 129, 4, 6, 60⟩,
  ⟨473, 136, 4, 6, 60⟩,
  ⟨473, 137, 4, 6, 72⟩,
  ⟨473, 144, 4, 6, 60⟩,
  ⟨473, 192, 4, 6, 60⟩,
  ⟨473, 193, 4, 8, 72⟩,
  ⟨473, 200, 4, 8, 72⟩,
  ⟨473, 201, 4, 8, 78⟩,
  ⟨473, 208, 4, 8, 72⟩,
  ⟨473, 256, 6, 6, 36⟩,
  ⟨473, 257, 4, 6, 60⟩,
  ⟨473, 264, 4, 6, 60⟩,
  ⟨473, 265, 4, 6, 72⟩,
  ⟨473, 272, 4, 6, 60⟩,
  ⟨473, 320, 4, 6, 60⟩,
  ⟨473, 321, 4, 8, 72⟩,
  ⟨473, 328, 4, 8, 72⟩,
  ⟨473, 329, 4, 8, 78⟩,
  ⟨473, 336, 4, 8, 72⟩,
  ⟨473, 384, 4, 6, 60⟩,
  ⟨473, 385, 4, 8, 72⟩,
  ⟨473, 392, 4, 8, 72⟩,
  ⟨473, 393, 4, 8, 78⟩,
  ⟨473, 400, 4, 8, 72⟩,
  ⟨473, 448, 4, 8, 72⟩,
  ⟨473, 449, 2, 10, 80⟩,
  ⟨473, 456, 2, 10, 80⟩,
  ⟨473, 457, 2, 10, 80⟩,
  ⟨473, 464, 2, 10, 78⟩]

theorem erdos1011PriceS9A6L5EdgeRange472Keys : erdos1011PriceS9A6L5EdgeRange472Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange472Domain 472 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange472Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange472Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange472 {R J : Nat}
    (hR : 472 ≤ R ∧ R < 474) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange472Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange472Keys erdos1011PriceS9A6L5EdgeRange472Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange472
