import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range401Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range401Table : List Erdos1011PriceWitness := [
  ⟨401, 1, 8, 8, 36⟩,
  ⟨401, 16, 8, 8, 36⟩,
  ⟨401, 128, 8, 8, 36⟩,
  ⟨401, 129, 8, 10, 54⟩,
  ⟨401, 144, 8, 10, 54⟩,
  ⟨401, 256, 8, 8, 36⟩,
  ⟨401, 257, 8, 10, 54⟩,
  ⟨401, 272, 8, 10, 54⟩,
  ⟨401, 384, 6, 10, 52⟩,
  ⟨401, 385, 6, 10, 52⟩,
  ⟨401, 400, 6, 10, 52⟩,
  ⟨402, 2, 10, 6, 38⟩,
  ⟨402, 16, 10, 6, 38⟩,
  ⟨402, 18, 8, 8, 56⟩,
  ⟨402, 128, 8, 10, 38⟩,
  ⟨402, 130, 8, 10, 56⟩,
  ⟨402, 144, 8, 10, 56⟩,
  ⟨402, 146, 8, 10, 58⟩,
  ⟨402, 256, 8, 10, 38⟩,
  ⟨402, 258, 8, 10, 56⟩,
  ⟨402, 272, 8, 10, 56⟩,
  ⟨402, 274, 8, 10, 58⟩,
  ⟨402, 384, 6, 10, 48⟩,
  ⟨402, 386, 6, 10, 50⟩,
  ⟨402, 400, 6, 10, 50⟩,
  ⟨402, 402, 0, 10, 40⟩,
  ⟨403, 1, 8, 8, 40⟩,
  ⟨403, 2, 8, 6, 40⟩,
  ⟨403, 16, 8, 6, 40⟩,
  ⟨403, 18, 6, 8, 64⟩,
  ⟨403, 128, 8, 8, 40⟩,
  ⟨403, 129, 6, 8, 64⟩,
  ⟨403, 130, 6, 8, 64⟩,
  ⟨403, 144, 6, 8, 64⟩,
  ⟨403, 146, 6, 8, 74⟩,
  ⟨403, 256, 8, 8, 40⟩,
  ⟨403, 257, 6, 8, 64⟩,
  ⟨403, 258, 6, 8, 64⟩,
  ⟨403, 272, 6, 8, 64⟩,
  ⟨403, 274, 6, 8, 74⟩,
  ⟨403, 384, 6, 8, 64⟩,
  ⟨403, 385, 6, 10, 70⟩,
  ⟨403, 386, 6, 10, 72⟩,
  ⟨403, 400, 6, 10, 72⟩,
  ⟨403, 402, 6, 10, 68⟩,
  ⟨404, 4, 10, 6, 38⟩,
  ⟨404, 16, 10, 6, 38⟩,
  ⟨404, 20, 8, 8, 56⟩,
  ⟨404, 128, 8, 10, 38⟩,
  ⟨404, 132, 8, 10, 56⟩,
  ⟨404, 144, 8, 10, 56⟩,
  ⟨404, 148, 8, 10, 58⟩,
  ⟨404, 256, 8, 10, 38⟩,
  ⟨404, 260, 8, 10, 56⟩,
  ⟨404, 272, 8, 10, 56⟩,
  ⟨404, 276, 8, 10, 58⟩,
  ⟨404, 384, 6, 10, 48⟩,
  ⟨404, 388, 6, 10, 50⟩,
  ⟨404, 400, 6, 10, 50⟩,
  ⟨404, 404, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L5Range401Keys : erdos1011PriceS9A5L5Range401Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range401Domain 401 4 := by decide +kernel

theorem erdos1011PriceS9A5L5Range401Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range401Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range401 {R J : Nat}
    (hR : 401 ≤ R ∧ R < 405) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range401Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range401Keys erdos1011PriceS9A5L5Range401Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range401
