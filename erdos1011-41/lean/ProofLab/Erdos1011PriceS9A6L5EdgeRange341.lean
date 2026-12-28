import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange341Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange341Table : List Erdos1011PriceWitness := [
  ⟨341, 1, 8, 6, 44⟩,
  ⟨341, 4, 8, 4, 42⟩,
  ⟨341, 5, 8, 6, 68⟩,
  ⟨341, 16, 8, 6, 44⟩,
  ⟨341, 20, 8, 6, 68⟩,
  ⟨341, 64, 8, 8, 44⟩,
  ⟨341, 65, 6, 8, 70⟩,
  ⟨341, 68, 8, 8, 68⟩,
  ⟨341, 69, 6, 8, 80⟩,
  ⟨341, 80, 6, 8, 70⟩,
  ⟨341, 84, 6, 8, 80⟩,
  ⟨341, 256, 8, 8, 44⟩,
  ⟨341, 257, 6, 8, 70⟩,
  ⟨341, 260, 8, 8, 68⟩,
  ⟨341, 261, 6, 8, 80⟩,
  ⟨341, 272, 6, 8, 70⟩,
  ⟨341, 276, 6, 8, 80⟩,
  ⟨341, 320, 6, 10, 62⟩,
  ⟨341, 321, 4, 10, 70⟩,
  ⟨341, 324, 6, 10, 72⟩,
  ⟨341, 325, 4, 10, 72⟩,
  ⟨341, 336, 4, 10, 70⟩,
  ⟨341, 340, 4, 10, 72⟩,
  ⟨342, 2, 8, 6, 44⟩,
  ⟨342, 4, 8, 6, 44⟩,
  ⟨342, 16, 8, 4, 42⟩,
  ⟨342, 18, 8, 6, 68⟩,
  ⟨342, 20, 8, 6, 68⟩,
  ⟨342, 64, 8, 8, 44⟩,
  ⟨342, 66, 6, 8, 70⟩,
  ⟨342, 68, 6, 8, 70⟩,
  ⟨342, 80, 8, 8, 68⟩,
  ⟨342, 82, 6, 8, 80⟩,
  ⟨342, 84, 6, 8, 80⟩,
  ⟨342, 256, 8, 8, 44⟩,
  ⟨342, 258, 6, 8, 70⟩,
  ⟨342, 260, 6, 8, 70⟩,
  ⟨342, 272, 8, 8, 68⟩,
  ⟨342, 274, 6, 8, 80⟩,
  ⟨342, 276, 6, 8, 80⟩,
  ⟨342, 320, 6, 10, 62⟩,
  ⟨342, 322, 4, 10, 70⟩,
  ⟨342, 324, 4, 10, 70⟩,
  ⟨342, 336, 6, 10, 72⟩,
  ⟨342, 338, 4, 10, 72⟩,
  ⟨342, 340, 4, 10, 72⟩,
  ⟨343, 1, 6, 6, 44⟩,
  ⟨343, 2, 6, 6, 44⟩,
  ⟨343, 4, 6, 4, 44⟩,
  ⟨343, 5, 6, 6, 70⟩,
  ⟨343, 16, 6, 4, 44⟩,
  ⟨343, 18, 6, 6, 70⟩,
  ⟨343, 20, 6, 6, 70⟩,
  ⟨343, 64, 6, 6, 44⟩,
  ⟨343, 65, 6, 8, 70⟩,
  ⟨343, 66, 6, 8, 70⟩,
  ⟨343, 68, 6, 6, 70⟩,
  ⟨343, 69, 5, 8, 86⟩,
  ⟨343, 80, 6, 6, 70⟩,
  ⟨343, 82, 5, 8, 86⟩,
  ⟨343, 84, 6, 8, 86⟩,
  ⟨343, 256, 6, 6, 44⟩,
  ⟨343, 257, 6, 8, 70⟩,
  ⟨343, 258, 6, 8, 70⟩,
  ⟨343, 260, 6, 6, 70⟩,
  ⟨343, 261, 5, 8, 86⟩,
  ⟨343, 272, 6, 6, 70⟩,
  ⟨343, 274, 5, 8, 86⟩,
  ⟨343, 276, 6, 8, 86⟩,
  ⟨343, 320, 6, 8, 70⟩,
  ⟨343, 321, 4, 10, 82⟩,
  ⟨343, 322, 4, 10, 82⟩,
  ⟨343, 324, 4, 8, 86⟩,
  ⟨343, 325, 4, 10, 88⟩,
  ⟨343, 336, 4, 8, 86⟩,
  ⟨343, 338, 4, 10, 88⟩,
  ⟨343, 340, 4, 10, 94⟩]

theorem erdos1011PriceS9A6L5EdgeRange341Keys : erdos1011PriceS9A6L5EdgeRange341Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange341Domain 341 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange341Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange341Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange341 {R J : Nat}
    (hR : 341 ≤ R ∧ R < 344) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange341Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange341Keys erdos1011PriceS9A6L5EdgeRange341Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange341
