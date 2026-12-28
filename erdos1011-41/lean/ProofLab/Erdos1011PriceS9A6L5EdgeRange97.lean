import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange97Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 10, 8, 28⟩,
  ⟨97, 32, 10, 10, 30⟩,
  ⟨97, 33, 10, 10, 40⟩,
  ⟨97, 64, 10, 10, 30⟩,
  ⟨97, 65, 10, 10, 40⟩,
  ⟨97, 96, 6, 12, 40⟩,
  ⟨97, 97, 0, 12, 36⟩,
  ⟨98, 2, 10, 8, 28⟩,
  ⟨98, 32, 10, 10, 30⟩,
  ⟨98, 34, 10, 10, 40⟩,
  ⟨98, 64, 10, 10, 30⟩,
  ⟨98, 66, 10, 10, 40⟩,
  ⟨98, 96, 6, 12, 40⟩,
  ⟨98, 98, 0, 12, 36⟩,
  ⟨99, 1, 8, 8, 36⟩,
  ⟨99, 2, 8, 8, 36⟩,
  ⟨99, 32, 8, 8, 36⟩,
  ⟨99, 33, 8, 10, 54⟩,
  ⟨99, 34, 8, 10, 54⟩,
  ⟨99, 64, 8, 8, 36⟩,
  ⟨99, 65, 8, 10, 54⟩,
  ⟨99, 66, 8, 10, 54⟩,
  ⟨99, 96, 6, 10, 54⟩,
  ⟨99, 97, 6, 10, 58⟩,
  ⟨99, 98, 6, 10, 58⟩,
  ⟨100, 4, 10, 8, 28⟩,
  ⟨100, 32, 10, 10, 30⟩,
  ⟨100, 36, 10, 10, 40⟩,
  ⟨100, 64, 10, 10, 30⟩,
  ⟨100, 68, 10, 10, 40⟩,
  ⟨100, 96, 6, 12, 40⟩,
  ⟨100, 100, 0, 12, 36⟩,
  ⟨101, 1, 10, 6, 38⟩,
  ⟨101, 4, 10, 6, 38⟩,
  ⟨101, 5, 8, 8, 56⟩,
  ⟨101, 32, 8, 10, 38⟩,
  ⟨101, 33, 8, 10, 56⟩,
  ⟨101, 36, 8, 10, 56⟩,
  ⟨101, 37, 8, 10, 58⟩,
  ⟨101, 64, 8, 10, 38⟩,
  ⟨101, 65, 8, 10, 56⟩,
  ⟨101, 68, 8, 10, 56⟩,
  ⟨101, 69, 8, 10, 58⟩,
  ⟨101, 96, 6, 10, 52⟩,
  ⟨101, 97, 6, 10, 56⟩,
  ⟨101, 100, 6, 10, 56⟩,
  ⟨101, 101, 0, 12, 48⟩,
  ⟨102, 2, 8, 8, 36⟩,
  ⟨102, 4, 8, 8, 36⟩,
  ⟨102, 32, 8, 8, 36⟩,
  ⟨102, 34, 8, 10, 54⟩,
  ⟨102, 36, 8, 10, 54⟩,
  ⟨102, 64, 8, 8, 36⟩,
  ⟨102, 66, 8, 10, 54⟩,
  ⟨102, 68, 8, 10, 54⟩,
  ⟨102, 96, 6, 10, 54⟩,
  ⟨102, 98, 6, 10, 58⟩,
  ⟨102, 100, 6, 10, 58⟩,
  ⟨103, 1, 8, 6, 40⟩,
  ⟨103, 2, 8, 8, 40⟩,
  ⟨103, 4, 8, 6, 40⟩,
  ⟨103, 5, 6, 8, 64⟩,
  ⟨103, 32, 8, 8, 40⟩,
  ⟨103, 33, 6, 8, 64⟩,
  ⟨103, 34, 6, 8, 64⟩,
  ⟨103, 36, 6, 8, 64⟩,
  ⟨103, 37, 6, 8, 74⟩,
  ⟨103, 64, 8, 8, 40⟩,
  ⟨103, 65, 6, 8, 64⟩,
  ⟨103, 66, 6, 8, 64⟩,
  ⟨103, 68, 6, 8, 64⟩,
  ⟨103, 69, 6, 8, 74⟩,
  ⟨103, 96, 6, 8, 64⟩,
  ⟨103, 97, 6, 10, 74⟩,
  ⟨103, 98, 6, 10, 74⟩,
  ⟨103, 100, 6, 10, 74⟩,
  ⟨103, 101, 6, 10, 74⟩]

theorem erdos1011PriceS9A6L5EdgeRange97Keys : erdos1011PriceS9A6L5EdgeRange97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange97Domain 97 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange97Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 104) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange97Keys erdos1011PriceS9A6L5EdgeRange97Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange97
