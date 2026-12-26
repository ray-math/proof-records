import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange447J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS9A6L5EdgeRange447J0Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 3, 3, 32⟩,
  ⟨447, 2, 3, 3, 32⟩,
  ⟨447, 4, 3, 3, 32⟩,
  ⟨447, 5, 3, 5, 53⟩,
  ⟨447, 8, 3, 3, 32⟩,
  ⟨447, 9, 3, 5, 53⟩,
  ⟨447, 10, 3, 5, 53⟩,
  ⟨447, 16, 3, 3, 32⟩,
  ⟨447, 18, 3, 5, 53⟩,
  ⟨447, 20, 3, 5, 53⟩,
  ⟨447, 32, 3, 3, 32⟩,
  ⟨447, 33, 3, 5, 53⟩,
  ⟨447, 34, 3, 5, 53⟩,
  ⟨447, 36, 3, 5, 53⟩,
  ⟨447, 37, 3, 6, 72⟩,
  ⟨447, 40, 3, 5, 53⟩,
  ⟨447, 41, 3, 6, 72⟩,
  ⟨447, 42, 3, 6, 72⟩,
  ⟨447, 48, 3, 5, 53⟩,
  ⟨447, 50, 3, 6, 72⟩,
  ⟨447, 52, 3, 6, 72⟩,
  ⟨447, 128, 3, 3, 32⟩,
  ⟨447, 129, 3, 5, 53⟩,
  ⟨447, 130, 3, 5, 53⟩,
  ⟨447, 132, 3, 5, 53⟩,
  ⟨447, 133, 3, 6, 72⟩,
  ⟨447, 136, 3, 5, 53⟩,
  ⟨447, 137, 3, 6, 72⟩,
  ⟨447, 138, 3, 6, 72⟩,
  ⟨447, 144, 3, 5, 53⟩,
  ⟨447, 146, 3, 6, 72⟩,
  ⟨447, 148, 3, 6, 72⟩,
  ⟨447, 160, 3, 5, 53⟩,
  ⟨447, 161, 3, 7, 72⟩,
  ⟨447, 162, 3, 7, 72⟩,
  ⟨447, 164, 3, 7, 72⟩,
  ⟨447, 165, 3, 8, 87⟩,
  ⟨447, 168, 3, 7, 72⟩,
  ⟨447, 169, 3, 8, 87⟩,
  ⟨447, 170, 3, 8, 87⟩,
  ⟨447, 176, 3, 7, 72⟩,
  ⟨447, 178, 3, 8, 87⟩,
  ⟨447, 180, 3, 8, 87⟩,
  ⟨447, 256, 3, 3, 32⟩,
  ⟨447, 257, 3, 5, 53⟩,
  ⟨447, 258, 3, 5, 53⟩,
  ⟨447, 260, 3, 5, 53⟩,
  ⟨447, 261, 3, 6, 72⟩,
  ⟨447, 264, 3, 5, 53⟩,
  ⟨447, 265, 3, 6, 72⟩,
  ⟨447, 266, 3, 6, 72⟩,
  ⟨447, 272, 3, 5, 53⟩,
  ⟨447, 274, 3, 6, 72⟩,
  ⟨447, 276, 3, 6, 72⟩,
  ⟨447, 288, 3, 5, 53⟩,
  ⟨447, 289, 3, 7, 72⟩,
  ⟨447, 290, 3, 7, 72⟩,
  ⟨447, 292, 3, 7, 72⟩,
  ⟨447, 293, 3, 8, 87⟩,
  ⟨447, 296, 3, 7, 72⟩,
  ⟨447, 297, 3, 8, 87⟩,
  ⟨447, 298, 3, 8, 87⟩,
  ⟨447, 304, 3, 7, 72⟩,
  ⟨447, 306, 3, 8, 87⟩,
  ⟨447, 308, 3, 8, 87⟩,
  ⟨447, 384, 3, 5, 53⟩,
  ⟨447, 385, 3, 7, 72⟩,
  ⟨447, 386, 3, 7, 72⟩,
  ⟨447, 388, 3, 7, 72⟩,
  ⟨447, 389, 3, 8, 87⟩,
  ⟨447, 392, 3, 7, 72⟩,
  ⟨447, 393, 3, 8, 87⟩,
  ⟨447, 394, 3, 8, 87⟩,
  ⟨447, 400, 3, 7, 72⟩,
  ⟨447, 402, 3, 8, 87⟩,
  ⟨447, 404, 3, 8, 87⟩,
  ⟨447, 416, 3, 7, 72⟩,
  ⟨447, 417, 2, 8, 84⟩,
  ⟨447, 418, 2, 8, 84⟩,
  ⟨447, 420, 2, 8, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange447J0Keys : erdos1011PriceS9A6L5EdgeRange447J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange447J0Domain 447 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange447J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange447J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange447J0 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange447J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange447J0Keys erdos1011PriceS9A6L5EdgeRange447J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange447J0
