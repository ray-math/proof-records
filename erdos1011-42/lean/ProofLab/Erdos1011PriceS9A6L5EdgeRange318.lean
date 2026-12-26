import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange318Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange318Table : List Erdos1011PriceWitness := [
  ⟨318, 2, 6, 4, 44⟩,
  ⟨318, 4, 6, 6, 44⟩,
  ⟨318, 8, 6, 6, 44⟩,
  ⟨318, 10, 6, 6, 70⟩,
  ⟨318, 16, 6, 4, 44⟩,
  ⟨318, 18, 6, 6, 70⟩,
  ⟨318, 20, 6, 6, 70⟩,
  ⟨318, 32, 6, 6, 44⟩,
  ⟨318, 34, 6, 6, 70⟩,
  ⟨318, 36, 6, 8, 70⟩,
  ⟨318, 40, 6, 8, 70⟩,
  ⟨318, 42, 5, 8, 86⟩,
  ⟨318, 48, 6, 6, 70⟩,
  ⟨318, 50, 6, 8, 86⟩,
  ⟨318, 52, 5, 8, 86⟩,
  ⟨318, 256, 6, 6, 44⟩,
  ⟨318, 258, 6, 6, 70⟩,
  ⟨318, 260, 6, 8, 70⟩,
  ⟨318, 264, 6, 8, 70⟩,
  ⟨318, 266, 5, 8, 86⟩,
  ⟨318, 272, 6, 6, 70⟩,
  ⟨318, 274, 6, 8, 86⟩,
  ⟨318, 276, 5, 8, 86⟩,
  ⟨318, 288, 6, 8, 70⟩,
  ⟨318, 290, 4, 8, 86⟩,
  ⟨318, 292, 4, 10, 82⟩,
  ⟨318, 296, 4, 10, 82⟩,
  ⟨318, 298, 4, 10, 88⟩,
  ⟨318, 304, 4, 8, 86⟩,
  ⟨318, 306, 4, 10, 94⟩,
  ⟨318, 308, 4, 10, 88⟩,
  ⟨319, 1, 4, 4, 42⟩,
  ⟨319, 2, 4, 4, 42⟩,
  ⟨319, 4, 4, 4, 42⟩,
  ⟨319, 5, 4, 6, 64⟩,
  ⟨319, 8, 4, 4, 42⟩,
  ⟨319, 9, 4, 6, 64⟩,
  ⟨319, 10, 4, 6, 64⟩,
  ⟨319, 16, 4, 4, 42⟩,
  ⟨319, 18, 4, 6, 64⟩,
  ⟨319, 20, 4, 6, 64⟩,
  ⟨319, 32, 4, 4, 42⟩,
  ⟨319, 33, 4, 6, 64⟩,
  ⟨319, 34, 4, 6, 64⟩,
  ⟨319, 36, 4, 6, 64⟩,
  ⟨319, 37, 4, 8, 82⟩,
  ⟨319, 40, 4, 6, 64⟩,
  ⟨319, 41, 4, 8, 82⟩,
  ⟨319, 42, 4, 8, 82⟩,
  ⟨319, 48, 4, 6, 64⟩,
  ⟨319, 50, 4, 8, 82⟩,
  ⟨319, 52, 4, 8, 82⟩,
  ⟨319, 256, 4, 4, 42⟩,
  ⟨319, 257, 4, 6, 64⟩,
  ⟨319, 258, 4, 6, 64⟩,
  ⟨319, 260, 4, 6, 64⟩,
  ⟨319, 261, 4, 8, 82⟩,
  ⟨319, 264, 4, 6, 64⟩,
  ⟨319, 265, 4, 8, 82⟩,
  ⟨319, 266, 4, 8, 82⟩,
  ⟨319, 272, 4, 6, 64⟩,
  ⟨319, 274, 4, 8, 82⟩,
  ⟨319, 276, 4, 8, 82⟩,
  ⟨319, 288, 4, 6, 64⟩,
  ⟨319, 289, 4, 8, 82⟩,
  ⟨319, 290, 4, 8, 82⟩,
  ⟨319, 292, 4, 8, 82⟩,
  ⟨319, 293, 4, 10, 96⟩,
  ⟨319, 296, 4, 8, 82⟩,
  ⟨319, 297, 4, 10, 96⟩,
  ⟨319, 298, 4, 10, 96⟩,
  ⟨319, 304, 4, 8, 82⟩,
  ⟨319, 306, 4, 10, 96⟩,
  ⟨319, 308, 4, 10, 96⟩,
  ⟨320, 64, 10, 10, 20⟩,
  ⟨320, 256, 10, 10, 20⟩,
  ⟨320, 320, 0, 12, 24⟩]

theorem erdos1011PriceS9A6L5EdgeRange318Keys : erdos1011PriceS9A6L5EdgeRange318Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange318Domain 318 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange318Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange318Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange318 {R J : Nat}
    (hR : 318 ≤ R ∧ R < 321) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange318Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange318Keys erdos1011PriceS9A6L5EdgeRange318Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange318
