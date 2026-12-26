import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange298Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange298Table : List Erdos1011PriceWitness := [
  ⟨298, 2, 10, 6, 38⟩,
  ⟨298, 8, 10, 6, 38⟩,
  ⟨298, 10, 8, 8, 56⟩,
  ⟨298, 32, 8, 10, 38⟩,
  ⟨298, 34, 8, 10, 56⟩,
  ⟨298, 40, 8, 10, 56⟩,
  ⟨298, 42, 8, 10, 58⟩,
  ⟨298, 256, 8, 10, 38⟩,
  ⟨298, 258, 8, 10, 56⟩,
  ⟨298, 264, 8, 10, 56⟩,
  ⟨298, 266, 8, 10, 58⟩,
  ⟨298, 288, 6, 10, 52⟩,
  ⟨298, 290, 6, 10, 56⟩,
  ⟨298, 296, 6, 10, 56⟩,
  ⟨298, 298, 0, 12, 48⟩,
  ⟨299, 1, 8, 6, 44⟩,
  ⟨299, 2, 8, 6, 44⟩,
  ⟨299, 8, 8, 4, 42⟩,
  ⟨299, 9, 8, 6, 68⟩,
  ⟨299, 10, 8, 6, 68⟩,
  ⟨299, 32, 8, 8, 44⟩,
  ⟨299, 33, 6, 8, 70⟩,
  ⟨299, 34, 6, 8, 70⟩,
  ⟨299, 40, 8, 8, 68⟩,
  ⟨299, 41, 6, 8, 80⟩,
  ⟨299, 42, 6, 8, 80⟩,
  ⟨299, 256, 8, 8, 44⟩,
  ⟨299, 257, 6, 8, 70⟩,
  ⟨299, 258, 6, 8, 70⟩,
  ⟨299, 264, 8, 8, 68⟩,
  ⟨299, 265, 6, 8, 80⟩,
  ⟨299, 266, 6, 8, 80⟩,
  ⟨299, 288, 6, 10, 62⟩,
  ⟨299, 289, 4, 10, 70⟩,
  ⟨299, 290, 4, 10, 70⟩,
  ⟨299, 296, 6, 10, 72⟩,
  ⟨299, 297, 4, 10, 72⟩,
  ⟨299, 298, 4, 10, 72⟩,
  ⟨300, 4, 8, 8, 36⟩,
  ⟨300, 8, 8, 8, 36⟩,
  ⟨300, 32, 8, 8, 36⟩,
  ⟨300, 36, 8, 10, 54⟩,
  ⟨300, 40, 8, 10, 54⟩,
  ⟨300, 256, 8, 8, 36⟩,
  ⟨300, 260, 8, 10, 54⟩,
  ⟨300, 264, 8, 10, 54⟩,
  ⟨300, 288, 6, 10, 54⟩,
  ⟨300, 292, 6, 10, 58⟩,
  ⟨300, 296, 6, 10, 58⟩,
  ⟨301, 1, 8, 4, 42⟩,
  ⟨301, 4, 8, 6, 44⟩,
  ⟨301, 5, 8, 6, 68⟩,
  ⟨301, 8, 8, 6, 44⟩,
  ⟨301, 9, 8, 6, 68⟩,
  ⟨301, 32, 8, 8, 44⟩,
  ⟨301, 33, 8, 8, 68⟩,
  ⟨301, 36, 6, 8, 70⟩,
  ⟨301, 37, 6, 8, 80⟩,
  ⟨301, 40, 6, 8, 70⟩,
  ⟨301, 41, 6, 8, 80⟩,
  ⟨301, 256, 8, 8, 44⟩,
  ⟨301, 257, 8, 8, 68⟩,
  ⟨301, 260, 6, 8, 70⟩,
  ⟨301, 261, 6, 8, 80⟩,
  ⟨301, 264, 6, 8, 70⟩,
  ⟨301, 265, 6, 8, 80⟩,
  ⟨301, 288, 6, 10, 62⟩,
  ⟨301, 289, 6, 10, 72⟩,
  ⟨301, 292, 4, 10, 70⟩,
  ⟨301, 293, 4, 10, 72⟩,
  ⟨301, 296, 4, 10, 70⟩,
  ⟨301, 297, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange298Keys : erdos1011PriceS9A6L5EdgeRange298Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange298Domain 298 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange298Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange298Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange298 {R J : Nat}
    (hR : 298 ≤ R ∧ R < 302) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange298Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange298Keys erdos1011PriceS9A6L5EdgeRange298Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange298
