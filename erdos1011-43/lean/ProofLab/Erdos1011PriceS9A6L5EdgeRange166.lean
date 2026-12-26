import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange166Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange166Table : List Erdos1011PriceWitness := [
  ⟨166, 2, 8, 8, 36⟩,
  ⟨166, 4, 8, 8, 36⟩,
  ⟨166, 32, 8, 8, 36⟩,
  ⟨166, 34, 8, 10, 54⟩,
  ⟨166, 36, 8, 10, 54⟩,
  ⟨166, 128, 8, 8, 36⟩,
  ⟨166, 130, 8, 10, 54⟩,
  ⟨166, 132, 8, 10, 54⟩,
  ⟨166, 160, 6, 10, 54⟩,
  ⟨166, 162, 6, 10, 58⟩,
  ⟨166, 164, 6, 10, 58⟩,
  ⟨167, 1, 8, 6, 40⟩,
  ⟨167, 2, 8, 8, 40⟩,
  ⟨167, 4, 8, 6, 40⟩,
  ⟨167, 5, 6, 8, 64⟩,
  ⟨167, 32, 8, 8, 40⟩,
  ⟨167, 33, 6, 8, 64⟩,
  ⟨167, 34, 6, 8, 64⟩,
  ⟨167, 36, 6, 8, 64⟩,
  ⟨167, 37, 6, 8, 74⟩,
  ⟨167, 128, 8, 8, 40⟩,
  ⟨167, 129, 6, 8, 64⟩,
  ⟨167, 130, 6, 8, 64⟩,
  ⟨167, 132, 6, 8, 64⟩,
  ⟨167, 133, 6, 8, 74⟩,
  ⟨167, 160, 6, 8, 64⟩,
  ⟨167, 161, 6, 10, 74⟩,
  ⟨167, 162, 6, 10, 74⟩,
  ⟨167, 164, 6, 10, 74⟩,
  ⟨167, 165, 6, 10, 74⟩,
  ⟨168, 8, 10, 8, 28⟩,
  ⟨168, 32, 10, 10, 30⟩,
  ⟨168, 40, 10, 10, 40⟩,
  ⟨168, 128, 10, 10, 30⟩,
  ⟨168, 136, 10, 10, 40⟩,
  ⟨168, 160, 6, 12, 40⟩,
  ⟨168, 168, 0, 12, 36⟩,
  ⟨169, 1, 10, 6, 38⟩,
  ⟨169, 8, 10, 6, 38⟩,
  ⟨169, 9, 8, 8, 56⟩,
  ⟨169, 32, 8, 10, 38⟩,
  ⟨169, 33, 8, 10, 56⟩,
  ⟨169, 40, 8, 10, 56⟩,
  ⟨169, 41, 8, 10, 58⟩,
  ⟨169, 128, 8, 10, 38⟩,
  ⟨169, 129, 8, 10, 56⟩,
  ⟨169, 136, 8, 10, 56⟩,
  ⟨169, 137, 8, 10, 58⟩,
  ⟨169, 160, 6, 10, 52⟩,
  ⟨169, 161, 6, 10, 56⟩,
  ⟨169, 168, 6, 10, 56⟩,
  ⟨169, 169, 0, 12, 48⟩,
  ⟨170, 2, 10, 6, 38⟩,
  ⟨170, 8, 10, 6, 38⟩,
  ⟨170, 10, 8, 8, 56⟩,
  ⟨170, 32, 8, 10, 38⟩,
  ⟨170, 34, 8, 10, 56⟩,
  ⟨170, 40, 8, 10, 56⟩,
  ⟨170, 42, 8, 10, 58⟩,
  ⟨170, 128, 8, 10, 38⟩,
  ⟨170, 130, 8, 10, 56⟩,
  ⟨170, 136, 8, 10, 56⟩,
  ⟨170, 138, 8, 10, 58⟩,
  ⟨170, 160, 6, 10, 52⟩,
  ⟨170, 162, 6, 10, 56⟩,
  ⟨170, 168, 6, 10, 56⟩,
  ⟨170, 170, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange166Keys : erdos1011PriceS9A6L5EdgeRange166Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange166Domain 166 5 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange166Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange166Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange166 {R J : Nat}
    (hR : 166 ≤ R ∧ R < 171) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange166Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange166Keys erdos1011PriceS9A6L5EdgeRange166Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange166
