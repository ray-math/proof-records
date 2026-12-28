import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range290Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range290Table : List Erdos1011PriceWitness := [
  ⟨290, 2, 10, 8, 28⟩,
  ⟨290, 32, 8, 10, 28⟩,
  ⟨290, 34, 8, 10, 38⟩,
  ⟨290, 256, 8, 8, 30⟩,
  ⟨290, 258, 8, 10, 40⟩,
  ⟨290, 288, 8, 10, 36⟩,
  ⟨290, 290, 0, 10, 30⟩,
  ⟨291, 1, 8, 10, 36⟩,
  ⟨291, 2, 8, 8, 38⟩,
  ⟨291, 32, 8, 8, 38⟩,
  ⟨291, 33, 8, 10, 54⟩,
  ⟨291, 34, 8, 8, 56⟩,
  ⟨291, 256, 8, 8, 38⟩,
  ⟨291, 258, 8, 10, 56⟩,
  ⟨291, 288, 8, 8, 54⟩,
  ⟨291, 290, 8, 10, 58⟩,
  ⟨292, 4, 10, 10, 30⟩,
  ⟨292, 32, 10, 10, 30⟩,
  ⟨292, 36, 8, 10, 40⟩,
  ⟨292, 256, 10, 10, 30⟩,
  ⟨292, 260, 8, 10, 40⟩,
  ⟨292, 288, 8, 10, 40⟩,
  ⟨292, 292, 0, 10, 30⟩,
  ⟨293, 1, 8, 8, 38⟩,
  ⟨293, 4, 8, 8, 38⟩,
  ⟨293, 5, 8, 8, 58⟩,
  ⟨293, 32, 8, 8, 38⟩,
  ⟨293, 33, 8, 8, 56⟩,
  ⟨293, 36, 8, 8, 54⟩,
  ⟨293, 37, 8, 10, 58⟩,
  ⟨293, 256, 8, 10, 36⟩,
  ⟨293, 260, 8, 10, 54⟩,
  ⟨293, 288, 8, 10, 52⟩,
  ⟨293, 292, 8, 10, 54⟩,
  ⟨294, 2, 8, 8, 38⟩,
  ⟨294, 4, 8, 10, 36⟩,
  ⟨294, 32, 8, 8, 38⟩,
  ⟨294, 34, 8, 8, 56⟩,
  ⟨294, 36, 8, 10, 52⟩,
  ⟨294, 256, 8, 8, 38⟩,
  ⟨294, 258, 8, 8, 58⟩,
  ⟨294, 260, 8, 10, 54⟩,
  ⟨294, 288, 8, 8, 54⟩,
  ⟨294, 290, 8, 10, 58⟩,
  ⟨294, 292, 8, 10, 54⟩,
  ⟨295, 1, 8, 8, 40⟩,
  ⟨295, 2, 8, 8, 40⟩,
  ⟨295, 4, 8, 8, 40⟩,
  ⟨295, 5, 8, 8, 68⟩,
  ⟨295, 32, 8, 6, 40⟩,
  ⟨295, 33, 8, 8, 66⟩,
  ⟨295, 34, 8, 8, 66⟩,
  ⟨295, 36, 8, 8, 64⟩,
  ⟨295, 37, 6, 10, 78⟩,
  ⟨295, 256, 8, 8, 40⟩,
  ⟨295, 258, 8, 8, 68⟩,
  ⟨295, 260, 8, 8, 66⟩,
  ⟨295, 288, 8, 8, 64⟩,
  ⟨295, 290, 6, 10, 78⟩,
  ⟨295, 292, 8, 8, 74⟩,
  ⟨296, 8, 10, 8, 28⟩,
  ⟨296, 32, 8, 8, 30⟩,
  ⟨296, 40, 8, 10, 40⟩,
  ⟨296, 256, 8, 10, 28⟩,
  ⟨296, 264, 8, 10, 38⟩,
  ⟨296, 288, 8, 10, 36⟩,
  ⟨296, 296, 0, 10, 30⟩,
  ⟨297, 1, 8, 10, 38⟩,
  ⟨297, 8, 10, 8, 38⟩,
  ⟨297, 9, 8, 8, 56⟩,
  ⟨297, 32, 10, 8, 38⟩,
  ⟨297, 33, 8, 10, 56⟩,
  ⟨297, 40, 8, 8, 58⟩,
  ⟨297, 41, 8, 10, 58⟩,
  ⟨297, 256, 8, 10, 38⟩,
  ⟨297, 264, 8, 10, 56⟩,
  ⟨297, 288, 8, 8, 56⟩,
  ⟨297, 296, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range290Keys : erdos1011PriceS10A5L9Range290Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range290Domain 290 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range290Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range290Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range290 {R J : Nat}
    (hR : 290 ≤ R ∧ R < 298) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range290Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range290Keys erdos1011PriceS10A5L9Range290Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range290
