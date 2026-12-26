import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange255J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 229))
def erdos1011PriceS9A6L5EdgeRange255J0Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 3, 3, 32⟩,
  ⟨255, 2, 3, 3, 32⟩,
  ⟨255, 4, 3, 3, 32⟩,
  ⟨255, 5, 3, 5, 53⟩,
  ⟨255, 8, 3, 3, 32⟩,
  ⟨255, 9, 3, 5, 53⟩,
  ⟨255, 10, 3, 5, 53⟩,
  ⟨255, 16, 3, 3, 32⟩,
  ⟨255, 18, 3, 5, 53⟩,
  ⟨255, 20, 3, 5, 53⟩,
  ⟨255, 32, 3, 3, 32⟩,
  ⟨255, 33, 3, 5, 53⟩,
  ⟨255, 34, 3, 5, 53⟩,
  ⟨255, 36, 3, 5, 53⟩,
  ⟨255, 37, 3, 6, 72⟩,
  ⟨255, 40, 3, 5, 53⟩,
  ⟨255, 41, 3, 6, 72⟩,
  ⟨255, 42, 3, 6, 72⟩,
  ⟨255, 48, 3, 5, 53⟩,
  ⟨255, 50, 3, 6, 72⟩,
  ⟨255, 52, 3, 6, 72⟩,
  ⟨255, 64, 3, 3, 32⟩,
  ⟨255, 65, 3, 5, 53⟩,
  ⟨255, 66, 3, 5, 53⟩,
  ⟨255, 68, 3, 5, 53⟩,
  ⟨255, 69, 3, 6, 72⟩,
  ⟨255, 72, 3, 5, 53⟩,
  ⟨255, 73, 3, 6, 72⟩,
  ⟨255, 74, 3, 6, 72⟩,
  ⟨255, 80, 3, 5, 53⟩,
  ⟨255, 82, 3, 6, 72⟩,
  ⟨255, 84, 3, 6, 72⟩,
  ⟨255, 96, 3, 5, 53⟩,
  ⟨255, 97, 3, 7, 72⟩,
  ⟨255, 98, 3, 7, 72⟩,
  ⟨255, 100, 3, 7, 72⟩,
  ⟨255, 101, 3, 8, 87⟩,
  ⟨255, 104, 3, 7, 72⟩,
  ⟨255, 105, 3, 8, 87⟩,
  ⟨255, 106, 3, 8, 87⟩,
  ⟨255, 112, 3, 7, 72⟩,
  ⟨255, 114, 3, 8, 87⟩,
  ⟨255, 116, 3, 8, 87⟩,
  ⟨255, 128, 3, 3, 32⟩,
  ⟨255, 129, 3, 5, 53⟩,
  ⟨255, 130, 3, 5, 53⟩,
  ⟨255, 132, 3, 5, 53⟩,
  ⟨255, 133, 3, 6, 72⟩,
  ⟨255, 136, 3, 5, 53⟩,
  ⟨255, 137, 3, 6, 72⟩,
  ⟨255, 138, 3, 6, 72⟩,
  ⟨255, 144, 3, 5, 53⟩,
  ⟨255, 146, 3, 6, 72⟩,
  ⟨255, 148, 3, 6, 72⟩,
  ⟨255, 160, 3, 5, 53⟩,
  ⟨255, 161, 3, 7, 72⟩,
  ⟨255, 162, 3, 7, 72⟩,
  ⟨255, 164, 3, 7, 72⟩,
  ⟨255, 165, 3, 8, 87⟩,
  ⟨255, 168, 3, 7, 72⟩,
  ⟨255, 169, 3, 8, 87⟩,
  ⟨255, 170, 3, 8, 87⟩,
  ⟨255, 176, 3, 7, 72⟩,
  ⟨255, 178, 3, 8, 87⟩,
  ⟨255, 180, 3, 8, 87⟩,
  ⟨255, 192, 3, 5, 53⟩,
  ⟨255, 193, 3, 7, 72⟩,
  ⟨255, 194, 3, 7, 72⟩,
  ⟨255, 196, 3, 7, 72⟩,
  ⟨255, 197, 3, 8, 87⟩,
  ⟨255, 200, 3, 7, 72⟩,
  ⟨255, 201, 3, 8, 87⟩,
  ⟨255, 202, 3, 8, 87⟩,
  ⟨255, 208, 3, 7, 72⟩,
  ⟨255, 210, 3, 8, 87⟩,
  ⟨255, 212, 3, 8, 87⟩,
  ⟨255, 224, 3, 7, 72⟩,
  ⟨255, 225, 2, 8, 84⟩,
  ⟨255, 226, 2, 8, 84⟩,
  ⟨255, 228, 2, 8, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange255J0Keys : erdos1011PriceS9A6L5EdgeRange255J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange255J0Domain 255 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange255J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange255J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange255J0 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 229)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange255J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange255J0Keys erdos1011PriceS9A6L5EdgeRange255J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange255J0
