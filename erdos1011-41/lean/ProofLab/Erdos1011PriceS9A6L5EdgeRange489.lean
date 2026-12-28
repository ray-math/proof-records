import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange489Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 6, 2, 34⟩,
  ⟨489, 8, 6, 2, 34⟩,
  ⟨489, 9, 4, 4, 56⟩,
  ⟨489, 32, 6, 6, 36⟩,
  ⟨489, 33, 4, 6, 56⟩,
  ⟨489, 40, 4, 6, 56⟩,
  ⟨489, 41, 4, 6, 66⟩,
  ⟨489, 64, 6, 6, 36⟩,
  ⟨489, 65, 4, 6, 56⟩,
  ⟨489, 72, 4, 6, 56⟩,
  ⟨489, 73, 4, 6, 66⟩,
  ⟨489, 96, 4, 6, 56⟩,
  ⟨489, 97, 4, 6, 68⟩,
  ⟨489, 104, 4, 6, 68⟩,
  ⟨489, 105, 4, 8, 72⟩,
  ⟨489, 128, 6, 6, 36⟩,
  ⟨489, 129, 4, 6, 56⟩,
  ⟨489, 136, 4, 6, 56⟩,
  ⟨489, 137, 4, 6, 66⟩,
  ⟨489, 160, 4, 6, 56⟩,
  ⟨489, 161, 4, 6, 68⟩,
  ⟨489, 168, 4, 6, 68⟩,
  ⟨489, 169, 4, 8, 72⟩,
  ⟨489, 192, 4, 6, 56⟩,
  ⟨489, 193, 4, 6, 68⟩,
  ⟨489, 200, 4, 6, 68⟩,
  ⟨489, 201, 4, 8, 72⟩,
  ⟨489, 224, 3, 9, 67⟩,
  ⟨489, 225, 3, 9, 73⟩,
  ⟨489, 232, 3, 9, 73⟩,
  ⟨489, 233, 2, 10, 74⟩,
  ⟨489, 256, 6, 6, 36⟩,
  ⟨489, 257, 4, 6, 56⟩,
  ⟨489, 264, 4, 6, 56⟩,
  ⟨489, 265, 4, 6, 66⟩,
  ⟨489, 288, 4, 6, 56⟩,
  ⟨489, 289, 4, 6, 68⟩,
  ⟨489, 296, 4, 6, 68⟩,
  ⟨489, 297, 4, 8, 72⟩,
  ⟨489, 320, 4, 6, 56⟩,
  ⟨489, 321, 4, 6, 68⟩,
  ⟨489, 328, 4, 6, 68⟩,
  ⟨489, 329, 4, 8, 72⟩,
  ⟨489, 352, 3, 9, 67⟩,
  ⟨489, 353, 3, 9, 73⟩,
  ⟨489, 360, 3, 9, 73⟩,
  ⟨489, 361, 2, 10, 74⟩,
  ⟨489, 384, 4, 6, 56⟩,
  ⟨489, 385, 4, 6, 68⟩,
  ⟨489, 392, 4, 6, 68⟩,
  ⟨489, 393, 4, 8, 72⟩,
  ⟨489, 416, 3, 9, 67⟩,
  ⟨489, 417, 3, 9, 73⟩,
  ⟨489, 424, 3, 9, 73⟩,
  ⟨489, 425, 2, 10, 74⟩,
  ⟨489, 448, 3, 9, 67⟩,
  ⟨489, 449, 3, 9, 73⟩,
  ⟨489, 456, 3, 9, 73⟩,
  ⟨489, 457, 2, 10, 74⟩,
  ⟨489, 480, 0, 12, 64⟩,
  ⟨489, 481, 0, 10, 66⟩,
  ⟨489, 488, 0, 10, 66⟩,
  ⟨489, 489, 0, 10, 70⟩]

theorem erdos1011PriceS9A6L5EdgeRange489Keys : erdos1011PriceS9A6L5EdgeRange489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange489Domain 489 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange489Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 490) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange489Keys erdos1011PriceS9A6L5EdgeRange489Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange489
