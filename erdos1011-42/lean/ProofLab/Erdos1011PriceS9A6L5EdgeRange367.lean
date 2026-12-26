import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange367Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange367Table : List Erdos1011PriceWitness := [
  ⟨367, 1, 4, 2, 38⟩,
  ⟨367, 2, 4, 4, 38⟩,
  ⟨367, 4, 4, 4, 38⟩,
  ⟨367, 5, 4, 4, 60⟩,
  ⟨367, 8, 4, 2, 38⟩,
  ⟨367, 9, 4, 4, 60⟩,
  ⟨367, 10, 4, 4, 60⟩,
  ⟨367, 32, 4, 4, 38⟩,
  ⟨367, 33, 4, 4, 60⟩,
  ⟨367, 34, 4, 6, 60⟩,
  ⟨367, 36, 4, 6, 60⟩,
  ⟨367, 37, 4, 6, 76⟩,
  ⟨367, 40, 4, 4, 60⟩,
  ⟨367, 41, 4, 6, 76⟩,
  ⟨367, 42, 4, 6, 76⟩,
  ⟨367, 64, 4, 4, 38⟩,
  ⟨367, 65, 4, 4, 60⟩,
  ⟨367, 66, 4, 6, 60⟩,
  ⟨367, 68, 4, 6, 60⟩,
  ⟨367, 69, 4, 6, 76⟩,
  ⟨367, 72, 4, 4, 60⟩,
  ⟨367, 73, 4, 6, 76⟩,
  ⟨367, 74, 4, 6, 76⟩,
  ⟨367, 96, 4, 6, 60⟩,
  ⟨367, 97, 4, 6, 76⟩,
  ⟨367, 98, 3, 8, 77⟩,
  ⟨367, 100, 3, 8, 77⟩,
  ⟨367, 101, 3, 8, 87⟩,
  ⟨367, 104, 4, 6, 76⟩,
  ⟨367, 105, 4, 8, 88⟩,
  ⟨367, 106, 3, 8, 87⟩,
  ⟨367, 256, 4, 4, 38⟩,
  ⟨367, 257, 4, 4, 60⟩,
  ⟨367, 258, 4, 6, 60⟩,
  ⟨367, 260, 4, 6, 60⟩,
  ⟨367, 261, 4, 6, 76⟩,
  ⟨367, 264, 4, 4, 60⟩,
  ⟨367, 265, 4, 6, 76⟩,
  ⟨367, 266, 4, 6, 76⟩,
  ⟨367, 288, 4, 6, 60⟩,
  ⟨367, 289, 4, 6, 76⟩,
  ⟨367, 290, 3, 8, 77⟩,
  ⟨367, 292, 3, 8, 77⟩,
  ⟨367, 293, 3, 8, 87⟩,
  ⟨367, 296, 4, 6, 76⟩,
  ⟨367, 297, 4, 8, 88⟩,
  ⟨367, 298, 3, 8, 87⟩,
  ⟨367, 320, 4, 6, 60⟩,
  ⟨367, 321, 4, 6, 76⟩,
  ⟨367, 322, 3, 8, 77⟩,
  ⟨367, 324, 3, 8, 77⟩,
  ⟨367, 325, 3, 8, 87⟩,
  ⟨367, 328, 4, 6, 76⟩,
  ⟨367, 329, 4, 8, 88⟩,
  ⟨367, 330, 3, 8, 87⟩,
  ⟨367, 352, 3, 8, 76⟩,
  ⟨367, 353, 2, 10, 84⟩,
  ⟨367, 354, 2, 10, 82⟩,
  ⟨367, 356, 2, 10, 82⟩,
  ⟨367, 357, 2, 10, 86⟩,
  ⟨367, 360, 2, 10, 84⟩,
  ⟨367, 361, 2, 10, 88⟩,
  ⟨367, 362, 2, 10, 86⟩,
  ⟨368, 16, 8, 6, 30⟩,
  ⟨368, 32, 8, 8, 32⟩,
  ⟨368, 48, 8, 8, 48⟩,
  ⟨368, 64, 8, 8, 32⟩,
  ⟨368, 80, 8, 8, 48⟩,
  ⟨368, 96, 6, 10, 50⟩,
  ⟨368, 112, 6, 10, 54⟩,
  ⟨368, 256, 8, 8, 32⟩,
  ⟨368, 272, 8, 8, 48⟩,
  ⟨368, 288, 6, 10, 50⟩,
  ⟨368, 304, 6, 10, 54⟩,
  ⟨368, 320, 6, 10, 50⟩,
  ⟨368, 336, 6, 10, 54⟩,
  ⟨368, 352, 4, 10, 52⟩,
  ⟨368, 368, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange367Keys : erdos1011PriceS9A6L5EdgeRange367Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange367Domain 367 2 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange367Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange367Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange367 {R J : Nat}
    (hR : 367 ≤ R ∧ R < 369) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange367Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange367Keys erdos1011PriceS9A6L5EdgeRange367Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange367
