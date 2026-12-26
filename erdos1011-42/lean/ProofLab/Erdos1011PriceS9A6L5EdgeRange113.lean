import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange113Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 8, 8, 36⟩,
  ⟨113, 16, 8, 8, 36⟩,
  ⟨113, 32, 8, 8, 36⟩,
  ⟨113, 33, 8, 10, 54⟩,
  ⟨113, 48, 8, 10, 54⟩,
  ⟨113, 64, 8, 8, 36⟩,
  ⟨113, 65, 8, 10, 54⟩,
  ⟨113, 80, 8, 10, 54⟩,
  ⟨113, 96, 6, 10, 54⟩,
  ⟨113, 97, 6, 10, 58⟩,
  ⟨113, 112, 6, 10, 58⟩,
  ⟨114, 2, 10, 6, 38⟩,
  ⟨114, 16, 10, 6, 38⟩,
  ⟨114, 18, 8, 8, 56⟩,
  ⟨114, 32, 8, 10, 38⟩,
  ⟨114, 34, 8, 10, 56⟩,
  ⟨114, 48, 8, 10, 56⟩,
  ⟨114, 50, 8, 10, 58⟩,
  ⟨114, 64, 8, 10, 38⟩,
  ⟨114, 66, 8, 10, 56⟩,
  ⟨114, 80, 8, 10, 56⟩,
  ⟨114, 82, 8, 10, 58⟩,
  ⟨114, 96, 6, 10, 52⟩,
  ⟨114, 98, 6, 10, 56⟩,
  ⟨114, 112, 6, 10, 56⟩,
  ⟨114, 114, 0, 12, 48⟩,
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 6, 40⟩,
  ⟨115, 16, 8, 6, 40⟩,
  ⟨115, 18, 6, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 6, 8, 64⟩,
  ⟨115, 34, 6, 8, 64⟩,
  ⟨115, 48, 6, 8, 64⟩,
  ⟨115, 50, 6, 8, 74⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 65, 6, 8, 64⟩,
  ⟨115, 66, 6, 8, 64⟩,
  ⟨115, 80, 6, 8, 64⟩,
  ⟨115, 82, 6, 8, 74⟩,
  ⟨115, 96, 6, 8, 64⟩,
  ⟨115, 97, 6, 10, 74⟩,
  ⟨115, 98, 6, 10, 74⟩,
  ⟨115, 112, 6, 10, 74⟩,
  ⟨115, 114, 6, 10, 74⟩,
  ⟨116, 4, 10, 6, 38⟩,
  ⟨116, 16, 10, 6, 38⟩,
  ⟨116, 20, 8, 8, 56⟩,
  ⟨116, 32, 8, 10, 38⟩,
  ⟨116, 36, 8, 10, 56⟩,
  ⟨116, 48, 8, 10, 56⟩,
  ⟨116, 52, 8, 10, 58⟩,
  ⟨116, 64, 8, 10, 38⟩,
  ⟨116, 68, 8, 10, 56⟩,
  ⟨116, 80, 8, 10, 56⟩,
  ⟨116, 84, 8, 10, 58⟩,
  ⟨116, 96, 6, 10, 52⟩,
  ⟨116, 100, 6, 10, 56⟩,
  ⟨116, 112, 6, 10, 56⟩,
  ⟨116, 116, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange113Keys : erdos1011PriceS9A6L5EdgeRange113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange113Domain 113 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange113Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange113Keys erdos1011PriceS9A6L5EdgeRange113Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange113
