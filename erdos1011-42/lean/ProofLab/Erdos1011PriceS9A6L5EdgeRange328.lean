import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange328Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange328Table : List Erdos1011PriceWitness := [
  ⟨328, 8, 10, 8, 28⟩,
  ⟨328, 64, 10, 10, 30⟩,
  ⟨328, 72, 10, 10, 40⟩,
  ⟨328, 256, 10, 10, 30⟩,
  ⟨328, 264, 10, 10, 40⟩,
  ⟨328, 320, 6, 12, 40⟩,
  ⟨328, 328, 0, 12, 36⟩,
  ⟨329, 1, 10, 6, 38⟩,
  ⟨329, 8, 10, 6, 38⟩,
  ⟨329, 9, 8, 8, 56⟩,
  ⟨329, 64, 8, 10, 38⟩,
  ⟨329, 65, 8, 10, 56⟩,
  ⟨329, 72, 8, 10, 56⟩,
  ⟨329, 73, 8, 10, 58⟩,
  ⟨329, 256, 8, 10, 38⟩,
  ⟨329, 257, 8, 10, 56⟩,
  ⟨329, 264, 8, 10, 56⟩,
  ⟨329, 265, 8, 10, 58⟩,
  ⟨329, 320, 6, 10, 52⟩,
  ⟨329, 321, 6, 10, 56⟩,
  ⟨329, 328, 6, 10, 56⟩,
  ⟨329, 329, 0, 12, 48⟩,
  ⟨330, 2, 10, 6, 38⟩,
  ⟨330, 8, 10, 6, 38⟩,
  ⟨330, 10, 8, 8, 56⟩,
  ⟨330, 64, 8, 10, 38⟩,
  ⟨330, 66, 8, 10, 56⟩,
  ⟨330, 72, 8, 10, 56⟩,
  ⟨330, 74, 8, 10, 58⟩,
  ⟨330, 256, 8, 10, 38⟩,
  ⟨330, 258, 8, 10, 56⟩,
  ⟨330, 264, 8, 10, 56⟩,
  ⟨330, 266, 8, 10, 58⟩,
  ⟨330, 320, 6, 10, 52⟩,
  ⟨330, 322, 6, 10, 56⟩,
  ⟨330, 328, 6, 10, 56⟩,
  ⟨330, 330, 0, 12, 48⟩,
  ⟨331, 1, 8, 6, 44⟩,
  ⟨331, 2, 8, 6, 44⟩,
  ⟨331, 8, 8, 4, 42⟩,
  ⟨331, 9, 8, 6, 68⟩,
  ⟨331, 10, 8, 6, 68⟩,
  ⟨331, 64, 8, 8, 44⟩,
  ⟨331, 65, 6, 8, 70⟩,
  ⟨331, 66, 6, 8, 70⟩,
  ⟨331, 72, 8, 8, 68⟩,
  ⟨331, 73, 6, 8, 80⟩,
  ⟨331, 74, 6, 8, 80⟩,
  ⟨331, 256, 8, 8, 44⟩,
  ⟨331, 257, 6, 8, 70⟩,
  ⟨331, 258, 6, 8, 70⟩,
  ⟨331, 264, 8, 8, 68⟩,
  ⟨331, 265, 6, 8, 80⟩,
  ⟨331, 266, 6, 8, 80⟩,
  ⟨331, 320, 6, 10, 62⟩,
  ⟨331, 321, 4, 10, 70⟩,
  ⟨331, 322, 4, 10, 70⟩,
  ⟨331, 328, 6, 10, 72⟩,
  ⟨331, 329, 4, 10, 72⟩,
  ⟨331, 330, 4, 10, 72⟩,
  ⟨332, 4, 8, 8, 36⟩,
  ⟨332, 8, 8, 8, 36⟩,
  ⟨332, 64, 8, 8, 36⟩,
  ⟨332, 68, 8, 10, 54⟩,
  ⟨332, 72, 8, 10, 54⟩,
  ⟨332, 256, 8, 8, 36⟩,
  ⟨332, 260, 8, 10, 54⟩,
  ⟨332, 264, 8, 10, 54⟩,
  ⟨332, 320, 6, 10, 54⟩,
  ⟨332, 324, 6, 10, 58⟩,
  ⟨332, 328, 6, 10, 58⟩]

theorem erdos1011PriceS9A6L5EdgeRange328Keys : erdos1011PriceS9A6L5EdgeRange328Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange328Domain 328 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange328Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange328Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange328 {R J : Nat}
    (hR : 328 ≤ R ∧ R < 333) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange328Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange328Keys erdos1011PriceS9A6L5EdgeRange328Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange328
