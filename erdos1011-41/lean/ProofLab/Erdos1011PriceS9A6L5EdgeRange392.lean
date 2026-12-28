import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange392Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange392Table : List Erdos1011PriceWitness := [
  ⟨392, 8, 10, 8, 28⟩,
  ⟨392, 128, 10, 10, 30⟩,
  ⟨392, 136, 10, 10, 40⟩,
  ⟨392, 256, 10, 10, 30⟩,
  ⟨392, 264, 10, 10, 40⟩,
  ⟨392, 384, 6, 12, 40⟩,
  ⟨392, 392, 0, 12, 36⟩,
  ⟨393, 1, 10, 6, 38⟩,
  ⟨393, 8, 10, 6, 38⟩,
  ⟨393, 9, 8, 8, 56⟩,
  ⟨393, 128, 8, 10, 38⟩,
  ⟨393, 129, 8, 10, 56⟩,
  ⟨393, 136, 8, 10, 56⟩,
  ⟨393, 137, 8, 10, 58⟩,
  ⟨393, 256, 8, 10, 38⟩,
  ⟨393, 257, 8, 10, 56⟩,
  ⟨393, 264, 8, 10, 56⟩,
  ⟨393, 265, 8, 10, 58⟩,
  ⟨393, 384, 6, 10, 52⟩,
  ⟨393, 385, 6, 10, 56⟩,
  ⟨393, 392, 6, 10, 56⟩,
  ⟨393, 393, 0, 12, 48⟩,
  ⟨394, 2, 10, 6, 38⟩,
  ⟨394, 8, 10, 6, 38⟩,
  ⟨394, 10, 8, 8, 56⟩,
  ⟨394, 128, 8, 10, 38⟩,
  ⟨394, 130, 8, 10, 56⟩,
  ⟨394, 136, 8, 10, 56⟩,
  ⟨394, 138, 8, 10, 58⟩,
  ⟨394, 256, 8, 10, 38⟩,
  ⟨394, 258, 8, 10, 56⟩,
  ⟨394, 264, 8, 10, 56⟩,
  ⟨394, 266, 8, 10, 58⟩,
  ⟨394, 384, 6, 10, 52⟩,
  ⟨394, 386, 6, 10, 56⟩,
  ⟨394, 392, 6, 10, 56⟩,
  ⟨394, 394, 0, 12, 48⟩,
  ⟨395, 1, 8, 6, 44⟩,
  ⟨395, 2, 8, 6, 44⟩,
  ⟨395, 8, 8, 4, 42⟩,
  ⟨395, 9, 8, 6, 68⟩,
  ⟨395, 10, 8, 6, 68⟩,
  ⟨395, 128, 8, 8, 44⟩,
  ⟨395, 129, 6, 8, 70⟩,
  ⟨395, 130, 6, 8, 70⟩,
  ⟨395, 136, 8, 8, 68⟩,
  ⟨395, 137, 6, 8, 80⟩,
  ⟨395, 138, 6, 8, 80⟩,
  ⟨395, 256, 8, 8, 44⟩,
  ⟨395, 257, 6, 8, 70⟩,
  ⟨395, 258, 6, 8, 70⟩,
  ⟨395, 264, 8, 8, 68⟩,
  ⟨395, 265, 6, 8, 80⟩,
  ⟨395, 266, 6, 8, 80⟩,
  ⟨395, 384, 6, 10, 62⟩,
  ⟨395, 385, 4, 10, 70⟩,
  ⟨395, 386, 4, 10, 70⟩,
  ⟨395, 392, 6, 10, 72⟩,
  ⟨395, 393, 4, 10, 72⟩,
  ⟨395, 394, 4, 10, 72⟩,
  ⟨396, 4, 8, 8, 36⟩,
  ⟨396, 8, 8, 8, 36⟩,
  ⟨396, 128, 8, 8, 36⟩,
  ⟨396, 132, 8, 10, 54⟩,
  ⟨396, 136, 8, 10, 54⟩,
  ⟨396, 256, 8, 8, 36⟩,
  ⟨396, 260, 8, 10, 54⟩,
  ⟨396, 264, 8, 10, 54⟩,
  ⟨396, 384, 6, 10, 54⟩,
  ⟨396, 388, 6, 10, 58⟩,
  ⟨396, 392, 6, 10, 58⟩]

theorem erdos1011PriceS9A6L5EdgeRange392Keys : erdos1011PriceS9A6L5EdgeRange392Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange392Domain 392 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange392Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange392Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange392 {R J : Nat}
    (hR : 392 ≤ R ∧ R < 397) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange392Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange392Keys erdos1011PriceS9A6L5EdgeRange392Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange392
