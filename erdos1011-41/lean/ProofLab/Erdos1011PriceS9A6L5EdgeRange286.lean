import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange286Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange286Table : List Erdos1011PriceWitness := [
  ⟨286, 2, 8, 6, 46⟩,
  ⟨286, 4, 8, 8, 46⟩,
  ⟨286, 8, 8, 8, 46⟩,
  ⟨286, 10, 8, 8, 72⟩,
  ⟨286, 16, 8, 6, 46⟩,
  ⟨286, 18, 8, 8, 72⟩,
  ⟨286, 20, 8, 8, 72⟩,
  ⟨286, 256, 8, 8, 46⟩,
  ⟨286, 258, 8, 8, 72⟩,
  ⟨286, 260, 8, 10, 72⟩,
  ⟨286, 264, 8, 10, 72⟩,
  ⟨286, 266, 6, 10, 84⟩,
  ⟨286, 272, 8, 8, 72⟩,
  ⟨286, 274, 8, 10, 84⟩,
  ⟨286, 276, 6, 10, 84⟩,
  ⟨287, 1, 6, 6, 48⟩,
  ⟨287, 2, 6, 6, 48⟩,
  ⟨287, 4, 6, 6, 48⟩,
  ⟨287, 5, 6, 8, 74⟩,
  ⟨287, 8, 6, 6, 48⟩,
  ⟨287, 9, 6, 8, 74⟩,
  ⟨287, 10, 6, 8, 74⟩,
  ⟨287, 16, 6, 6, 48⟩,
  ⟨287, 18, 6, 8, 74⟩,
  ⟨287, 20, 6, 8, 74⟩,
  ⟨287, 256, 6, 6, 48⟩,
  ⟨287, 257, 6, 8, 74⟩,
  ⟨287, 258, 6, 8, 74⟩,
  ⟨287, 260, 6, 8, 74⟩,
  ⟨287, 261, 6, 10, 92⟩,
  ⟨287, 264, 6, 8, 74⟩,
  ⟨287, 265, 6, 10, 92⟩,
  ⟨287, 266, 6, 10, 92⟩,
  ⟨287, 272, 6, 8, 74⟩,
  ⟨287, 274, 6, 10, 92⟩,
  ⟨287, 276, 6, 10, 92⟩,
  ⟨288, 32, 10, 10, 20⟩,
  ⟨288, 256, 10, 10, 20⟩,
  ⟨288, 288, 0, 12, 24⟩,
  ⟨289, 1, 10, 8, 28⟩,
  ⟨289, 32, 10, 10, 30⟩,
  ⟨289, 33, 10, 10, 40⟩,
  ⟨289, 256, 10, 10, 30⟩,
  ⟨289, 257, 10, 10, 40⟩,
  ⟨289, 288, 6, 12, 40⟩,
  ⟨289, 289, 0, 12, 36⟩,
  ⟨290, 2, 10, 8, 28⟩,
  ⟨290, 32, 10, 10, 30⟩,
  ⟨290, 34, 10, 10, 40⟩,
  ⟨290, 256, 10, 10, 30⟩,
  ⟨290, 258, 10, 10, 40⟩,
  ⟨290, 288, 6, 12, 40⟩,
  ⟨290, 290, 0, 12, 36⟩,
  ⟨291, 1, 8, 8, 36⟩,
  ⟨291, 2, 8, 8, 36⟩,
  ⟨291, 32, 8, 8, 36⟩,
  ⟨291, 33, 8, 10, 54⟩,
  ⟨291, 34, 8, 10, 54⟩,
  ⟨291, 256, 8, 8, 36⟩,
  ⟨291, 257, 8, 10, 54⟩,
  ⟨291, 258, 8, 10, 54⟩,
  ⟨291, 288, 6, 10, 54⟩,
  ⟨291, 289, 6, 10, 58⟩,
  ⟨291, 290, 6, 10, 58⟩,
  ⟨292, 4, 10, 8, 28⟩,
  ⟨292, 32, 10, 10, 30⟩,
  ⟨292, 36, 10, 10, 40⟩,
  ⟨292, 256, 10, 10, 30⟩,
  ⟨292, 260, 10, 10, 40⟩,
  ⟨292, 288, 6, 12, 40⟩,
  ⟨292, 292, 0, 12, 36⟩]

theorem erdos1011PriceS9A6L5EdgeRange286Keys : erdos1011PriceS9A6L5EdgeRange286Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange286Domain 286 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange286Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange286Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange286 {R J : Nat}
    (hR : 286 ≤ R ∧ R < 293) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange286Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange286Keys erdos1011PriceS9A6L5EdgeRange286Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange286
