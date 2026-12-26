import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange337Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange337Table : List Erdos1011PriceWitness := [
  ⟨337, 1, 8, 8, 36⟩,
  ⟨337, 16, 8, 8, 36⟩,
  ⟨337, 64, 8, 8, 36⟩,
  ⟨337, 65, 8, 10, 54⟩,
  ⟨337, 80, 8, 10, 54⟩,
  ⟨337, 256, 8, 8, 36⟩,
  ⟨337, 257, 8, 10, 54⟩,
  ⟨337, 272, 8, 10, 54⟩,
  ⟨337, 320, 6, 10, 54⟩,
  ⟨337, 321, 6, 10, 58⟩,
  ⟨337, 336, 6, 10, 58⟩,
  ⟨338, 2, 10, 6, 38⟩,
  ⟨338, 16, 10, 6, 38⟩,
  ⟨338, 18, 8, 8, 56⟩,
  ⟨338, 64, 8, 10, 38⟩,
  ⟨338, 66, 8, 10, 56⟩,
  ⟨338, 80, 8, 10, 56⟩,
  ⟨338, 82, 8, 10, 58⟩,
  ⟨338, 256, 8, 10, 38⟩,
  ⟨338, 258, 8, 10, 56⟩,
  ⟨338, 272, 8, 10, 56⟩,
  ⟨338, 274, 8, 10, 58⟩,
  ⟨338, 320, 6, 10, 52⟩,
  ⟨338, 322, 6, 10, 56⟩,
  ⟨338, 336, 6, 10, 56⟩,
  ⟨338, 338, 0, 12, 48⟩,
  ⟨339, 1, 8, 8, 40⟩,
  ⟨339, 2, 8, 6, 40⟩,
  ⟨339, 16, 8, 6, 40⟩,
  ⟨339, 18, 6, 8, 64⟩,
  ⟨339, 64, 8, 8, 40⟩,
  ⟨339, 65, 6, 8, 64⟩,
  ⟨339, 66, 6, 8, 64⟩,
  ⟨339, 80, 6, 8, 64⟩,
  ⟨339, 82, 6, 8, 74⟩,
  ⟨339, 256, 8, 8, 40⟩,
  ⟨339, 257, 6, 8, 64⟩,
  ⟨339, 258, 6, 8, 64⟩,
  ⟨339, 272, 6, 8, 64⟩,
  ⟨339, 274, 6, 8, 74⟩,
  ⟨339, 320, 6, 8, 64⟩,
  ⟨339, 321, 6, 10, 74⟩,
  ⟨339, 322, 6, 10, 74⟩,
  ⟨339, 336, 6, 10, 74⟩,
  ⟨339, 338, 6, 10, 74⟩,
  ⟨340, 4, 10, 6, 38⟩,
  ⟨340, 16, 10, 6, 38⟩,
  ⟨340, 20, 8, 8, 56⟩,
  ⟨340, 64, 8, 10, 38⟩,
  ⟨340, 68, 8, 10, 56⟩,
  ⟨340, 80, 8, 10, 56⟩,
  ⟨340, 84, 8, 10, 58⟩,
  ⟨340, 256, 8, 10, 38⟩,
  ⟨340, 260, 8, 10, 56⟩,
  ⟨340, 272, 8, 10, 56⟩,
  ⟨340, 276, 8, 10, 58⟩,
  ⟨340, 320, 6, 10, 52⟩,
  ⟨340, 324, 6, 10, 56⟩,
  ⟨340, 336, 6, 10, 56⟩,
  ⟨340, 340, 0, 12, 48⟩]

theorem erdos1011PriceS9A6L5EdgeRange337Keys : erdos1011PriceS9A6L5EdgeRange337Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange337Domain 337 4 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange337Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange337Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange337 {R J : Nat}
    (hR : 337 ≤ R ∧ R < 341) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange337Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange337Keys erdos1011PriceS9A6L5EdgeRange337Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange337
