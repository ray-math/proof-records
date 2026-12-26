import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange104Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange104Table : List Erdos1011PriceWitness := [
  ⟨104, 8, 10, 8, 28⟩,
  ⟨104, 32, 10, 10, 30⟩,
  ⟨104, 40, 10, 10, 40⟩,
  ⟨104, 64, 10, 10, 30⟩,
  ⟨104, 72, 10, 10, 40⟩,
  ⟨104, 96, 6, 12, 40⟩,
  ⟨104, 104, 0, 12, 36⟩,
  ⟨105, 1, 10, 6, 38⟩,
  ⟨105, 8, 10, 6, 38⟩,
  ⟨105, 9, 8, 8, 56⟩,
  ⟨105, 32, 8, 10, 38⟩,
  ⟨105, 33, 8, 10, 56⟩,
  ⟨105, 40, 8, 10, 56⟩,
  ⟨105, 41, 8, 10, 58⟩,
  ⟨105, 64, 8, 10, 38⟩,
  ⟨105, 65, 8, 10, 56⟩,
  ⟨105, 72, 8, 10, 56⟩,
  ⟨105, 73, 8, 10, 58⟩,
  ⟨105, 96, 6, 10, 52⟩,
  ⟨105, 97, 6, 10, 56⟩,
  ⟨105, 104, 6, 10, 56⟩,
  ⟨105, 105, 0, 12, 48⟩,
  ⟨106, 2, 10, 6, 38⟩,
  ⟨106, 8, 10, 6, 38⟩,
  ⟨106, 10, 8, 8, 56⟩,
  ⟨106, 32, 8, 10, 38⟩,
  ⟨106, 34, 8, 10, 56⟩,
  ⟨106, 40, 8, 10, 56⟩,
  ⟨106, 42, 8, 10, 58⟩,
  ⟨106, 64, 8, 10, 38⟩,
  ⟨106, 66, 8, 10, 56⟩,
  ⟨106, 72, 8, 10, 56⟩,
  ⟨106, 74, 8, 10, 58⟩,
  ⟨106, 96, 6, 10, 52⟩,
  ⟨106, 98, 6, 10, 56⟩,
  ⟨106, 104, 6, 10, 56⟩,
  ⟨106, 106, 0, 12, 48⟩,
  ⟨107, 1, 8, 6, 44⟩,
  ⟨107, 2, 8, 6, 44⟩,
  ⟨107, 8, 8, 4, 42⟩,
  ⟨107, 9, 8, 6, 68⟩,
  ⟨107, 10, 8, 6, 68⟩,
  ⟨107, 32, 8, 8, 44⟩,
  ⟨107, 33, 6, 8, 70⟩,
  ⟨107, 34, 6, 8, 70⟩,
  ⟨107, 40, 8, 8, 68⟩,
  ⟨107, 41, 6, 8, 80⟩,
  ⟨107, 42, 6, 8, 80⟩,
  ⟨107, 64, 8, 8, 44⟩,
  ⟨107, 65, 6, 8, 70⟩,
  ⟨107, 66, 6, 8, 70⟩,
  ⟨107, 72, 8, 8, 68⟩,
  ⟨107, 73, 6, 8, 80⟩,
  ⟨107, 74, 6, 8, 80⟩,
  ⟨107, 96, 6, 10, 62⟩,
  ⟨107, 97, 4, 10, 70⟩,
  ⟨107, 98, 4, 10, 70⟩,
  ⟨107, 104, 6, 10, 72⟩,
  ⟨107, 105, 4, 10, 72⟩,
  ⟨107, 106, 4, 10, 72⟩,
  ⟨108, 4, 8, 8, 36⟩,
  ⟨108, 8, 8, 8, 36⟩,
  ⟨108, 32, 8, 8, 36⟩,
  ⟨108, 36, 8, 10, 54⟩,
  ⟨108, 40, 8, 10, 54⟩,
  ⟨108, 64, 8, 8, 36⟩,
  ⟨108, 68, 8, 10, 54⟩,
  ⟨108, 72, 8, 10, 54⟩,
  ⟨108, 96, 6, 10, 54⟩,
  ⟨108, 100, 6, 10, 58⟩,
  ⟨108, 104, 6, 10, 58⟩]

theorem erdos1011PriceS9A6L5EdgeRange104Keys : erdos1011PriceS9A6L5EdgeRange104Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange104Domain 104 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange104Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange104Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange104 {R J : Nat}
    (hR : 104 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange104Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange104Keys erdos1011PriceS9A6L5EdgeRange104Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange104
