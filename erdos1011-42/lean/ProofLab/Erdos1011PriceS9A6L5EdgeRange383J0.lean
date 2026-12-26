import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange383J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 357))
def erdos1011PriceS9A6L5EdgeRange383J0Table : List Erdos1011PriceWitness := [
  ⟨383, 1, 3, 3, 32⟩,
  ⟨383, 2, 3, 3, 32⟩,
  ⟨383, 4, 3, 3, 32⟩,
  ⟨383, 5, 3, 5, 53⟩,
  ⟨383, 8, 3, 3, 32⟩,
  ⟨383, 9, 3, 5, 53⟩,
  ⟨383, 10, 3, 5, 53⟩,
  ⟨383, 16, 3, 3, 32⟩,
  ⟨383, 18, 3, 5, 53⟩,
  ⟨383, 20, 3, 5, 53⟩,
  ⟨383, 32, 3, 3, 32⟩,
  ⟨383, 33, 3, 5, 53⟩,
  ⟨383, 34, 3, 5, 53⟩,
  ⟨383, 36, 3, 5, 53⟩,
  ⟨383, 37, 3, 6, 72⟩,
  ⟨383, 40, 3, 5, 53⟩,
  ⟨383, 41, 3, 6, 72⟩,
  ⟨383, 42, 3, 6, 72⟩,
  ⟨383, 48, 3, 5, 53⟩,
  ⟨383, 50, 3, 6, 72⟩,
  ⟨383, 52, 3, 6, 72⟩,
  ⟨383, 64, 3, 3, 32⟩,
  ⟨383, 65, 3, 5, 53⟩,
  ⟨383, 66, 3, 5, 53⟩,
  ⟨383, 68, 3, 5, 53⟩,
  ⟨383, 69, 3, 6, 72⟩,
  ⟨383, 72, 3, 5, 53⟩,
  ⟨383, 73, 3, 6, 72⟩,
  ⟨383, 74, 3, 6, 72⟩,
  ⟨383, 80, 3, 5, 53⟩,
  ⟨383, 82, 3, 6, 72⟩,
  ⟨383, 84, 3, 6, 72⟩,
  ⟨383, 96, 3, 5, 53⟩,
  ⟨383, 97, 3, 7, 72⟩,
  ⟨383, 98, 3, 7, 72⟩,
  ⟨383, 100, 3, 7, 72⟩,
  ⟨383, 101, 3, 8, 87⟩,
  ⟨383, 104, 3, 7, 72⟩,
  ⟨383, 105, 3, 8, 87⟩,
  ⟨383, 106, 3, 8, 87⟩,
  ⟨383, 112, 3, 7, 72⟩,
  ⟨383, 114, 3, 8, 87⟩,
  ⟨383, 116, 3, 8, 87⟩,
  ⟨383, 256, 3, 3, 32⟩,
  ⟨383, 257, 3, 5, 53⟩,
  ⟨383, 258, 3, 5, 53⟩,
  ⟨383, 260, 3, 5, 53⟩,
  ⟨383, 261, 3, 6, 72⟩,
  ⟨383, 264, 3, 5, 53⟩,
  ⟨383, 265, 3, 6, 72⟩,
  ⟨383, 266, 3, 6, 72⟩,
  ⟨383, 272, 3, 5, 53⟩,
  ⟨383, 274, 3, 6, 72⟩,
  ⟨383, 276, 3, 6, 72⟩,
  ⟨383, 288, 3, 5, 53⟩,
  ⟨383, 289, 3, 7, 72⟩,
  ⟨383, 290, 3, 7, 72⟩,
  ⟨383, 292, 3, 7, 72⟩,
  ⟨383, 293, 3, 8, 87⟩,
  ⟨383, 296, 3, 7, 72⟩,
  ⟨383, 297, 3, 8, 87⟩,
  ⟨383, 298, 3, 8, 87⟩,
  ⟨383, 304, 3, 7, 72⟩,
  ⟨383, 306, 3, 8, 87⟩,
  ⟨383, 308, 3, 8, 87⟩,
  ⟨383, 320, 3, 5, 53⟩,
  ⟨383, 321, 3, 7, 72⟩,
  ⟨383, 322, 3, 7, 72⟩,
  ⟨383, 324, 3, 7, 72⟩,
  ⟨383, 325, 3, 8, 87⟩,
  ⟨383, 328, 3, 7, 72⟩,
  ⟨383, 329, 3, 8, 87⟩,
  ⟨383, 330, 3, 8, 87⟩,
  ⟨383, 336, 3, 7, 72⟩,
  ⟨383, 338, 3, 8, 87⟩,
  ⟨383, 340, 3, 8, 87⟩,
  ⟨383, 352, 3, 7, 72⟩,
  ⟨383, 353, 2, 8, 84⟩,
  ⟨383, 354, 2, 8, 84⟩,
  ⟨383, 356, 2, 8, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange383J0Keys : erdos1011PriceS9A6L5EdgeRange383J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange383J0Domain 383 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange383J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange383J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange383J0 {R J : Nat}
    (hR : 383 ≤ R ∧ R < 384) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 357)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange383J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange383J0Keys erdos1011PriceS9A6L5EdgeRange383J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange383J0
