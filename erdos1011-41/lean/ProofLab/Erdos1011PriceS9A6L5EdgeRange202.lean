import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange202Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange202Table : List Erdos1011PriceWitness := [
  ⟨202, 2, 10, 6, 38⟩,
  ⟨202, 8, 10, 6, 38⟩,
  ⟨202, 10, 8, 8, 56⟩,
  ⟨202, 64, 8, 10, 38⟩,
  ⟨202, 66, 8, 10, 56⟩,
  ⟨202, 72, 8, 10, 56⟩,
  ⟨202, 74, 8, 10, 58⟩,
  ⟨202, 128, 8, 10, 38⟩,
  ⟨202, 130, 8, 10, 56⟩,
  ⟨202, 136, 8, 10, 56⟩,
  ⟨202, 138, 8, 10, 58⟩,
  ⟨202, 192, 6, 10, 52⟩,
  ⟨202, 194, 6, 10, 56⟩,
  ⟨202, 200, 6, 10, 56⟩,
  ⟨202, 202, 0, 12, 48⟩,
  ⟨203, 1, 8, 6, 44⟩,
  ⟨203, 2, 8, 6, 44⟩,
  ⟨203, 8, 8, 4, 42⟩,
  ⟨203, 9, 8, 6, 68⟩,
  ⟨203, 10, 8, 6, 68⟩,
  ⟨203, 64, 8, 8, 44⟩,
  ⟨203, 65, 6, 8, 70⟩,
  ⟨203, 66, 6, 8, 70⟩,
  ⟨203, 72, 8, 8, 68⟩,
  ⟨203, 73, 6, 8, 80⟩,
  ⟨203, 74, 6, 8, 80⟩,
  ⟨203, 128, 8, 8, 44⟩,
  ⟨203, 129, 6, 8, 70⟩,
  ⟨203, 130, 6, 8, 70⟩,
  ⟨203, 136, 8, 8, 68⟩,
  ⟨203, 137, 6, 8, 80⟩,
  ⟨203, 138, 6, 8, 80⟩,
  ⟨203, 192, 6, 10, 62⟩,
  ⟨203, 193, 4, 10, 70⟩,
  ⟨203, 194, 4, 10, 70⟩,
  ⟨203, 200, 6, 10, 72⟩,
  ⟨203, 201, 4, 10, 72⟩,
  ⟨203, 202, 4, 10, 72⟩,
  ⟨204, 4, 8, 8, 36⟩,
  ⟨204, 8, 8, 8, 36⟩,
  ⟨204, 64, 8, 8, 36⟩,
  ⟨204, 68, 8, 10, 54⟩,
  ⟨204, 72, 8, 10, 54⟩,
  ⟨204, 128, 8, 8, 36⟩,
  ⟨204, 132, 8, 10, 54⟩,
  ⟨204, 136, 8, 10, 54⟩,
  ⟨204, 192, 6, 10, 54⟩,
  ⟨204, 196, 6, 10, 58⟩,
  ⟨204, 200, 6, 10, 58⟩,
  ⟨205, 1, 8, 4, 42⟩,
  ⟨205, 4, 8, 6, 44⟩,
  ⟨205, 5, 8, 6, 68⟩,
  ⟨205, 8, 8, 6, 44⟩,
  ⟨205, 9, 8, 6, 68⟩,
  ⟨205, 64, 8, 8, 44⟩,
  ⟨205, 65, 8, 8, 68⟩,
  ⟨205, 68, 6, 8, 70⟩,
  ⟨205, 69, 6, 8, 80⟩,
  ⟨205, 72, 6, 8, 70⟩,
  ⟨205, 73, 6, 8, 80⟩,
  ⟨205, 128, 8, 8, 44⟩,
  ⟨205, 129, 8, 8, 68⟩,
  ⟨205, 132, 6, 8, 70⟩,
  ⟨205, 133, 6, 8, 80⟩,
  ⟨205, 136, 6, 8, 70⟩,
  ⟨205, 137, 6, 8, 80⟩,
  ⟨205, 192, 6, 10, 62⟩,
  ⟨205, 193, 6, 10, 72⟩,
  ⟨205, 196, 4, 10, 70⟩,
  ⟨205, 197, 4, 10, 72⟩,
  ⟨205, 200, 4, 10, 70⟩,
  ⟨205, 201, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange202Keys : erdos1011PriceS9A6L5EdgeRange202Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange202Domain 202 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange202Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange202Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange202 {R J : Nat}
    (hR : 202 ≤ R ∧ R < 206) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange202Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange202Keys erdos1011PriceS9A6L5EdgeRange202Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange202
