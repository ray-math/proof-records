import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange109Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange109Table : List Erdos1011PriceWitness := [
  ⟨109, 1, 8, 4, 42⟩,
  ⟨109, 4, 8, 6, 44⟩,
  ⟨109, 5, 8, 6, 68⟩,
  ⟨109, 8, 8, 6, 44⟩,
  ⟨109, 9, 8, 6, 68⟩,
  ⟨109, 32, 8, 8, 44⟩,
  ⟨109, 33, 8, 8, 68⟩,
  ⟨109, 36, 6, 8, 70⟩,
  ⟨109, 37, 6, 8, 80⟩,
  ⟨109, 40, 6, 8, 70⟩,
  ⟨109, 41, 6, 8, 80⟩,
  ⟨109, 64, 8, 8, 44⟩,
  ⟨109, 65, 8, 8, 68⟩,
  ⟨109, 68, 6, 8, 70⟩,
  ⟨109, 69, 6, 8, 80⟩,
  ⟨109, 72, 6, 8, 70⟩,
  ⟨109, 73, 6, 8, 80⟩,
  ⟨109, 96, 6, 10, 62⟩,
  ⟨109, 97, 6, 10, 72⟩,
  ⟨109, 100, 4, 10, 70⟩,
  ⟨109, 101, 4, 10, 72⟩,
  ⟨109, 104, 4, 10, 70⟩,
  ⟨109, 105, 4, 10, 72⟩,
  ⟨110, 2, 8, 6, 40⟩,
  ⟨110, 4, 8, 8, 40⟩,
  ⟨110, 8, 8, 6, 40⟩,
  ⟨110, 10, 6, 8, 64⟩,
  ⟨110, 32, 8, 8, 40⟩,
  ⟨110, 34, 6, 8, 64⟩,
  ⟨110, 36, 6, 8, 64⟩,
  ⟨110, 40, 6, 8, 64⟩,
  ⟨110, 42, 6, 8, 74⟩,
  ⟨110, 64, 8, 8, 40⟩,
  ⟨110, 66, 6, 8, 64⟩,
  ⟨110, 68, 6, 8, 64⟩,
  ⟨110, 72, 6, 8, 64⟩,
  ⟨110, 74, 6, 8, 74⟩,
  ⟨110, 96, 6, 8, 64⟩,
  ⟨110, 98, 6, 10, 74⟩,
  ⟨110, 100, 6, 10, 74⟩,
  ⟨110, 104, 6, 10, 74⟩,
  ⟨110, 106, 6, 10, 74⟩,
  ⟨111, 1, 6, 4, 44⟩,
  ⟨111, 2, 6, 6, 44⟩,
  ⟨111, 4, 6, 6, 44⟩,
  ⟨111, 5, 6, 6, 70⟩,
  ⟨111, 8, 6, 4, 44⟩,
  ⟨111, 9, 6, 6, 70⟩,
  ⟨111, 10, 6, 6, 70⟩,
  ⟨111, 32, 6, 6, 44⟩,
  ⟨111, 33, 6, 6, 70⟩,
  ⟨111, 34, 6, 8, 70⟩,
  ⟨111, 36, 6, 8, 70⟩,
  ⟨111, 37, 5, 8, 86⟩,
  ⟨111, 40, 6, 6, 70⟩,
  ⟨111, 41, 6, 8, 86⟩,
  ⟨111, 42, 5, 8, 86⟩,
  ⟨111, 64, 6, 6, 44⟩,
  ⟨111, 65, 6, 6, 70⟩,
  ⟨111, 66, 6, 8, 70⟩,
  ⟨111, 68, 6, 8, 70⟩,
  ⟨111, 69, 5, 8, 86⟩,
  ⟨111, 72, 6, 6, 70⟩,
  ⟨111, 73, 6, 8, 86⟩,
  ⟨111, 74, 5, 8, 86⟩,
  ⟨111, 96, 6, 8, 70⟩,
  ⟨111, 97, 4, 8, 86⟩,
  ⟨111, 98, 4, 10, 82⟩,
  ⟨111, 100, 4, 10, 82⟩,
  ⟨111, 101, 4, 10, 88⟩,
  ⟨111, 104, 4, 8, 86⟩,
  ⟨111, 105, 4, 10, 94⟩,
  ⟨111, 106, 4, 10, 88⟩,
  ⟨112, 16, 10, 8, 28⟩,
  ⟨112, 32, 10, 10, 30⟩,
  ⟨112, 48, 10, 10, 40⟩,
  ⟨112, 64, 10, 10, 30⟩,
  ⟨112, 80, 10, 10, 40⟩,
  ⟨112, 96, 6, 12, 40⟩,
  ⟨112, 112, 0, 12, 36⟩]

theorem erdos1011PriceS9A6L5EdgeRange109Keys : erdos1011PriceS9A6L5EdgeRange109Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange109Domain 109 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange109Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange109Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange109 {R J : Nat}
    (hR : 109 ≤ R ∧ R < 113) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange109Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange109Keys erdos1011PriceS9A6L5EdgeRange109Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange109
