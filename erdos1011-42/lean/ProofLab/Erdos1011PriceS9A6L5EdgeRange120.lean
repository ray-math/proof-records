import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange120Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 8, 8, 36⟩,
  ⟨120, 16, 8, 8, 36⟩,
  ⟨120, 32, 8, 8, 36⟩,
  ⟨120, 40, 8, 10, 54⟩,
  ⟨120, 48, 8, 10, 54⟩,
  ⟨120, 64, 8, 8, 36⟩,
  ⟨120, 72, 8, 10, 54⟩,
  ⟨120, 80, 8, 10, 54⟩,
  ⟨120, 96, 6, 10, 54⟩,
  ⟨120, 104, 6, 10, 58⟩,
  ⟨120, 112, 6, 10, 58⟩,
  ⟨121, 1, 8, 6, 40⟩,
  ⟨121, 8, 8, 6, 40⟩,
  ⟨121, 9, 6, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 6, 8, 64⟩,
  ⟨121, 40, 6, 8, 64⟩,
  ⟨121, 41, 6, 8, 74⟩,
  ⟨121, 48, 6, 8, 64⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 65, 6, 8, 64⟩,
  ⟨121, 72, 6, 8, 64⟩,
  ⟨121, 73, 6, 8, 74⟩,
  ⟨121, 80, 6, 8, 64⟩,
  ⟨121, 96, 6, 8, 64⟩,
  ⟨121, 97, 6, 10, 74⟩,
  ⟨121, 104, 6, 10, 74⟩,
  ⟨121, 105, 6, 10, 74⟩,
  ⟨121, 112, 6, 10, 74⟩,
  ⟨122, 2, 8, 4, 42⟩,
  ⟨122, 8, 8, 6, 44⟩,
  ⟨122, 10, 8, 6, 68⟩,
  ⟨122, 16, 8, 6, 44⟩,
  ⟨122, 18, 8, 6, 68⟩,
  ⟨122, 32, 8, 8, 44⟩,
  ⟨122, 34, 8, 8, 68⟩,
  ⟨122, 40, 6, 8, 70⟩,
  ⟨122, 42, 6, 8, 80⟩,
  ⟨122, 48, 6, 8, 70⟩,
  ⟨122, 50, 6, 8, 80⟩,
  ⟨122, 64, 8, 8, 44⟩,
  ⟨122, 66, 8, 8, 68⟩,
  ⟨122, 72, 6, 8, 70⟩,
  ⟨122, 74, 6, 8, 80⟩,
  ⟨122, 80, 6, 8, 70⟩,
  ⟨122, 82, 6, 8, 80⟩,
  ⟨122, 96, 6, 10, 62⟩,
  ⟨122, 98, 6, 10, 72⟩,
  ⟨122, 104, 4, 10, 70⟩,
  ⟨122, 106, 4, 10, 72⟩,
  ⟨122, 112, 4, 10, 70⟩,
  ⟨122, 114, 4, 10, 72⟩]

theorem erdos1011PriceS9A6L5EdgeRange120Keys : erdos1011PriceS9A6L5EdgeRange120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange120Domain 120 3 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange120Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange120Keys erdos1011PriceS9A6L5EdgeRange120Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange120
