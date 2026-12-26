import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range293Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range293Table : List Erdos1011PriceWitness := [
  ⟨293, 1, 10, 6, 38⟩,
  ⟨293, 4, 10, 6, 38⟩,
  ⟨293, 5, 8, 8, 56⟩,
  ⟨293, 32, 8, 10, 38⟩,
  ⟨293, 33, 8, 10, 56⟩,
  ⟨293, 36, 8, 10, 56⟩,
  ⟨293, 37, 8, 10, 58⟩,
  ⟨293, 256, 8, 10, 38⟩,
  ⟨293, 257, 8, 10, 56⟩,
  ⟨293, 260, 8, 10, 56⟩,
  ⟨293, 261, 8, 10, 58⟩,
  ⟨293, 288, 6, 10, 48⟩,
  ⟨293, 289, 6, 10, 50⟩,
  ⟨293, 292, 6, 10, 50⟩,
  ⟨293, 293, 0, 10, 40⟩,
  ⟨294, 2, 8, 8, 36⟩,
  ⟨294, 4, 8, 8, 36⟩,
  ⟨294, 32, 8, 8, 36⟩,
  ⟨294, 34, 8, 10, 54⟩,
  ⟨294, 36, 8, 10, 54⟩,
  ⟨294, 256, 8, 8, 36⟩,
  ⟨294, 258, 8, 10, 54⟩,
  ⟨294, 260, 8, 10, 54⟩,
  ⟨294, 288, 6, 10, 52⟩,
  ⟨294, 290, 6, 10, 52⟩,
  ⟨294, 292, 6, 10, 52⟩,
  ⟨295, 1, 8, 6, 40⟩,
  ⟨295, 2, 8, 8, 40⟩,
  ⟨295, 4, 8, 6, 40⟩,
  ⟨295, 5, 6, 8, 64⟩,
  ⟨295, 32, 8, 8, 40⟩,
  ⟨295, 33, 6, 8, 64⟩,
  ⟨295, 34, 6, 8, 64⟩,
  ⟨295, 36, 6, 8, 64⟩,
  ⟨295, 37, 6, 8, 74⟩,
  ⟨295, 256, 8, 8, 40⟩,
  ⟨295, 257, 6, 8, 64⟩,
  ⟨295, 258, 6, 8, 64⟩,
  ⟨295, 260, 6, 8, 64⟩,
  ⟨295, 261, 6, 8, 74⟩,
  ⟨295, 288, 6, 8, 64⟩,
  ⟨295, 289, 6, 10, 72⟩,
  ⟨295, 290, 6, 10, 70⟩,
  ⟨295, 292, 6, 10, 72⟩,
  ⟨295, 293, 6, 10, 68⟩,
  ⟨296, 8, 10, 8, 28⟩,
  ⟨296, 32, 10, 10, 30⟩,
  ⟨296, 40, 10, 10, 40⟩,
  ⟨296, 256, 10, 10, 30⟩,
  ⟨296, 264, 10, 10, 40⟩,
  ⟨296, 288, 6, 10, 36⟩,
  ⟨296, 296, 0, 10, 30⟩,
  ⟨297, 1, 10, 6, 38⟩,
  ⟨297, 8, 10, 6, 38⟩,
  ⟨297, 9, 8, 8, 56⟩,
  ⟨297, 32, 8, 10, 38⟩,
  ⟨297, 33, 8, 10, 56⟩,
  ⟨297, 40, 8, 10, 56⟩,
  ⟨297, 41, 8, 10, 58⟩,
  ⟨297, 256, 8, 10, 38⟩,
  ⟨297, 257, 8, 10, 56⟩,
  ⟨297, 264, 8, 10, 56⟩,
  ⟨297, 265, 8, 10, 58⟩,
  ⟨297, 288, 6, 10, 48⟩,
  ⟨297, 289, 6, 10, 50⟩,
  ⟨297, 296, 6, 10, 50⟩,
  ⟨297, 297, 0, 10, 40⟩]

theorem erdos1011PriceS9A5L5Range293Keys : erdos1011PriceS9A5L5Range293Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range293Domain 293 5 := by decide +kernel

theorem erdos1011PriceS9A5L5Range293Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range293Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range293 {R J : Nat}
    (hR : 293 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range293Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range293Keys erdos1011PriceS9A5L5Range293Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range293
