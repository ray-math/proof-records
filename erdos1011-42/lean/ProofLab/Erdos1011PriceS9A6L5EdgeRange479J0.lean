import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange479J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 453))
def erdos1011PriceS9A6L5EdgeRange479J0Table : List Erdos1011PriceWitness := [
  ⟨479, 1, 3, 3, 32⟩,
  ⟨479, 2, 3, 3, 32⟩,
  ⟨479, 4, 3, 3, 32⟩,
  ⟨479, 5, 3, 5, 53⟩,
  ⟨479, 8, 3, 3, 32⟩,
  ⟨479, 9, 3, 5, 53⟩,
  ⟨479, 10, 3, 5, 53⟩,
  ⟨479, 16, 3, 3, 32⟩,
  ⟨479, 18, 3, 5, 53⟩,
  ⟨479, 20, 3, 5, 53⟩,
  ⟨479, 64, 3, 3, 32⟩,
  ⟨479, 65, 3, 5, 53⟩,
  ⟨479, 66, 3, 5, 53⟩,
  ⟨479, 68, 3, 5, 53⟩,
  ⟨479, 69, 3, 6, 72⟩,
  ⟨479, 72, 3, 5, 53⟩,
  ⟨479, 73, 3, 6, 72⟩,
  ⟨479, 74, 3, 6, 72⟩,
  ⟨479, 80, 3, 5, 53⟩,
  ⟨479, 82, 3, 6, 72⟩,
  ⟨479, 84, 3, 6, 72⟩,
  ⟨479, 128, 3, 3, 32⟩,
  ⟨479, 129, 3, 5, 53⟩,
  ⟨479, 130, 3, 5, 53⟩,
  ⟨479, 132, 3, 5, 53⟩,
  ⟨479, 133, 3, 6, 72⟩,
  ⟨479, 136, 3, 5, 53⟩,
  ⟨479, 137, 3, 6, 72⟩,
  ⟨479, 138, 3, 6, 72⟩,
  ⟨479, 144, 3, 5, 53⟩,
  ⟨479, 146, 3, 6, 72⟩,
  ⟨479, 148, 3, 6, 72⟩,
  ⟨479, 192, 3, 5, 53⟩,
  ⟨479, 193, 3, 7, 72⟩,
  ⟨479, 194, 3, 7, 72⟩,
  ⟨479, 196, 3, 7, 72⟩,
  ⟨479, 197, 3, 8, 87⟩,
  ⟨479, 200, 3, 7, 72⟩,
  ⟨479, 201, 3, 8, 87⟩,
  ⟨479, 202, 3, 8, 87⟩,
  ⟨479, 208, 3, 7, 72⟩,
  ⟨479, 210, 3, 8, 87⟩,
  ⟨479, 212, 3, 8, 87⟩,
  ⟨479, 256, 3, 3, 32⟩,
  ⟨479, 257, 3, 5, 53⟩,
  ⟨479, 258, 3, 5, 53⟩,
  ⟨479, 260, 3, 5, 53⟩,
  ⟨479, 261, 3, 6, 72⟩,
  ⟨479, 264, 3, 5, 53⟩,
  ⟨479, 265, 3, 6, 72⟩,
  ⟨479, 266, 3, 6, 72⟩,
  ⟨479, 272, 3, 5, 53⟩,
  ⟨479, 274, 3, 6, 72⟩,
  ⟨479, 276, 3, 6, 72⟩,
  ⟨479, 320, 3, 5, 53⟩,
  ⟨479, 321, 3, 7, 72⟩,
  ⟨479, 322, 3, 7, 72⟩,
  ⟨479, 324, 3, 7, 72⟩,
  ⟨479, 325, 3, 8, 87⟩,
  ⟨479, 328, 3, 7, 72⟩,
  ⟨479, 329, 3, 8, 87⟩,
  ⟨479, 330, 3, 8, 87⟩,
  ⟨479, 336, 3, 7, 72⟩,
  ⟨479, 338, 3, 8, 87⟩,
  ⟨479, 340, 3, 8, 87⟩,
  ⟨479, 384, 3, 5, 53⟩,
  ⟨479, 385, 3, 7, 72⟩,
  ⟨479, 386, 3, 7, 72⟩,
  ⟨479, 388, 3, 7, 72⟩,
  ⟨479, 389, 3, 8, 87⟩,
  ⟨479, 392, 3, 7, 72⟩,
  ⟨479, 393, 3, 8, 87⟩,
  ⟨479, 394, 3, 8, 87⟩,
  ⟨479, 400, 3, 7, 72⟩,
  ⟨479, 402, 3, 8, 87⟩,
  ⟨479, 404, 3, 8, 87⟩,
  ⟨479, 448, 3, 7, 72⟩,
  ⟨479, 449, 2, 8, 84⟩,
  ⟨479, 450, 2, 8, 84⟩,
  ⟨479, 452, 2, 8, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange479J0Keys : erdos1011PriceS9A6L5EdgeRange479J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange479J0Domain 479 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange479J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange479J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange479J0 {R J : Nat}
    (hR : 479 ≤ R ∧ R < 480) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 453)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange479J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange479J0Keys erdos1011PriceS9A6L5EdgeRange479J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange479J0
