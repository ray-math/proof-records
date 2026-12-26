import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range384Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range384Table : List Erdos1011PriceWitness := [
  ⟨384, 128, 10, 10, 20⟩,
  ⟨384, 256, 10, 10, 20⟩,
  ⟨384, 384, 0, 10, 20⟩,
  ⟨385, 1, 10, 8, 28⟩,
  ⟨385, 128, 10, 10, 30⟩,
  ⟨385, 129, 10, 10, 40⟩,
  ⟨385, 256, 10, 10, 30⟩,
  ⟨385, 257, 10, 10, 40⟩,
  ⟨385, 384, 6, 10, 36⟩,
  ⟨385, 385, 0, 10, 30⟩,
  ⟨386, 2, 10, 8, 28⟩,
  ⟨386, 128, 10, 10, 30⟩,
  ⟨386, 130, 10, 10, 40⟩,
  ⟨386, 256, 10, 10, 30⟩,
  ⟨386, 258, 10, 10, 40⟩,
  ⟨386, 384, 6, 10, 36⟩,
  ⟨386, 386, 0, 10, 30⟩,
  ⟨387, 1, 8, 8, 36⟩,
  ⟨387, 2, 8, 8, 36⟩,
  ⟨387, 128, 8, 8, 36⟩,
  ⟨387, 129, 8, 10, 54⟩,
  ⟨387, 130, 8, 10, 54⟩,
  ⟨387, 256, 8, 8, 36⟩,
  ⟨387, 257, 8, 10, 54⟩,
  ⟨387, 258, 8, 10, 54⟩,
  ⟨387, 384, 6, 10, 52⟩,
  ⟨387, 385, 6, 10, 52⟩,
  ⟨387, 386, 6, 10, 52⟩,
  ⟨388, 4, 10, 8, 28⟩,
  ⟨388, 128, 10, 10, 30⟩,
  ⟨388, 132, 10, 10, 40⟩,
  ⟨388, 256, 10, 10, 30⟩,
  ⟨388, 260, 10, 10, 40⟩,
  ⟨388, 384, 6, 10, 36⟩,
  ⟨388, 388, 0, 10, 30⟩,
  ⟨389, 1, 10, 6, 38⟩,
  ⟨389, 4, 10, 6, 38⟩,
  ⟨389, 5, 8, 8, 56⟩,
  ⟨389, 128, 8, 10, 38⟩,
  ⟨389, 129, 8, 10, 56⟩,
  ⟨389, 132, 8, 10, 56⟩,
  ⟨389, 133, 8, 10, 58⟩,
  ⟨389, 256, 8, 10, 38⟩,
  ⟨389, 257, 8, 10, 56⟩,
  ⟨389, 260, 8, 10, 56⟩,
  ⟨389, 261, 8, 10, 58⟩,
  ⟨389, 384, 6, 10, 48⟩,
  ⟨389, 385, 6, 10, 50⟩,
  ⟨389, 388, 6, 10, 50⟩,
  ⟨389, 389, 0, 10, 40⟩,
  ⟨390, 2, 8, 8, 36⟩,
  ⟨390, 4, 8, 8, 36⟩,
  ⟨390, 128, 8, 8, 36⟩,
  ⟨390, 130, 8, 10, 54⟩,
  ⟨390, 132, 8, 10, 54⟩,
  ⟨390, 256, 8, 8, 36⟩,
  ⟨390, 258, 8, 10, 54⟩,
  ⟨390, 260, 8, 10, 54⟩,
  ⟨390, 384, 6, 10, 52⟩,
  ⟨390, 386, 6, 10, 52⟩,
  ⟨390, 388, 6, 10, 52⟩,
  ⟨391, 1, 8, 6, 40⟩,
  ⟨391, 2, 8, 8, 40⟩,
  ⟨391, 4, 8, 6, 40⟩,
  ⟨391, 5, 6, 8, 64⟩,
  ⟨391, 128, 8, 8, 40⟩,
  ⟨391, 129, 6, 8, 64⟩,
  ⟨391, 130, 6, 8, 64⟩,
  ⟨391, 132, 6, 8, 64⟩,
  ⟨391, 133, 6, 8, 74⟩,
  ⟨391, 256, 8, 8, 40⟩,
  ⟨391, 257, 6, 8, 64⟩,
  ⟨391, 258, 6, 8, 64⟩,
  ⟨391, 260, 6, 8, 64⟩,
  ⟨391, 261, 6, 8, 74⟩,
  ⟨391, 384, 6, 8, 64⟩,
  ⟨391, 385, 6, 10, 72⟩,
  ⟨391, 386, 6, 10, 70⟩,
  ⟨391, 388, 6, 10, 72⟩,
  ⟨391, 389, 6, 10, 68⟩]

theorem erdos1011PriceS9A5L5Range384Keys : erdos1011PriceS9A5L5Range384Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range384Domain 384 8 := by decide +kernel

theorem erdos1011PriceS9A5L5Range384Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range384Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range384 {R J : Nat}
    (hR : 384 ≤ R ∧ R < 392) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range384Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range384Keys erdos1011PriceS9A5L5Range384Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range384
