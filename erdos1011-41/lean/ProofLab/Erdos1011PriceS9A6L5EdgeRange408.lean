import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange408Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange408Table : List Erdos1011PriceWitness := [
  ⟨408, 8, 8, 8, 36⟩,
  ⟨408, 16, 8, 8, 36⟩,
  ⟨408, 128, 8, 8, 36⟩,
  ⟨408, 136, 8, 10, 54⟩,
  ⟨408, 144, 8, 10, 54⟩,
  ⟨408, 256, 8, 8, 36⟩,
  ⟨408, 264, 8, 10, 54⟩,
  ⟨408, 272, 8, 10, 54⟩,
  ⟨408, 384, 6, 10, 54⟩,
  ⟨408, 392, 6, 10, 58⟩,
  ⟨408, 400, 6, 10, 58⟩,
  ⟨409, 1, 8, 6, 40⟩,
  ⟨409, 8, 8, 6, 40⟩,
  ⟨409, 9, 6, 8, 64⟩,
  ⟨409, 16, 8, 8, 40⟩,
  ⟨409, 128, 8, 8, 40⟩,
  ⟨409, 129, 6, 8, 64⟩,
  ⟨409, 136, 6, 8, 64⟩,
  ⟨409, 137, 6, 8, 74⟩,
  ⟨409, 144, 6, 8, 64⟩,
  ⟨409, 256, 8, 8, 40⟩,
  ⟨409, 257, 6, 8, 64⟩,
  ⟨409, 264, 6, 8, 64⟩,
  ⟨409, 265, 6, 8, 74⟩,
  ⟨409, 272, 6, 8, 64⟩,
  ⟨409, 384, 6, 8, 64⟩,
  ⟨409, 385, 6, 10, 74⟩,
  ⟨409, 392, 6, 10, 74⟩,
  ⟨409, 393, 6, 10, 74⟩,
  ⟨409, 400, 6, 10, 74⟩,
  ⟨410, 2, 8, 4, 42⟩,
  ⟨410, 8, 8, 6, 44⟩,
  ⟨410, 10, 8, 6, 68⟩,
  ⟨410, 16, 8, 6, 44⟩,
  ⟨410, 18, 8, 6, 68⟩,
  ⟨410, 128, 8, 8, 44⟩,
  ⟨410, 130, 8, 8, 68⟩,
  ⟨410, 136, 6, 8, 70⟩,
  ⟨410, 138, 6, 8, 80⟩,
  ⟨410, 144, 6, 8, 70⟩,
  ⟨410, 146, 6, 8, 80⟩,
  ⟨410, 256, 8, 8, 44⟩,
  ⟨410, 258, 8, 8, 68⟩,
  ⟨410, 264, 6, 8, 70⟩,
  ⟨410, 266, 6, 8, 80⟩,
  ⟨410, 272, 6, 8, 70⟩,
  ⟨410, 274, 6, 8, 80⟩,
  ⟨410, 384, 6, 10, 62⟩,
  ⟨410, 386, 6, 10, 72⟩,
  ⟨410, 392, 4, 10, 70⟩,
  ⟨410, 394, 4, 10, 72⟩,
  ⟨410, 400, 4, 10, 70⟩,
  ⟨410, 402, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange408Keys : erdos1011PriceS9A6L5EdgeRange408Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange408Domain 408 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange408Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange408Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange408 {R J : Nat}
    (hR : 408 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange408Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange408Keys erdos1011PriceS9A6L5EdgeRange408Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange408
