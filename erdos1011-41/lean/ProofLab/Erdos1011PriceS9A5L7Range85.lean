import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range85Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range85Table : List Erdos1011PriceWitness := [
  ⟨85, 1, 8, 8, 36⟩,
  ⟨85, 4, 8, 6, 36⟩,
  ⟨85, 5, 8, 8, 54⟩,
  ⟨85, 16, 8, 6, 36⟩,
  ⟨85, 17, 8, 8, 52⟩,
  ⟨85, 20, 8, 8, 52⟩,
  ⟨85, 21, 8, 8, 56⟩,
  ⟨85, 64, 8, 8, 36⟩,
  ⟨85, 68, 8, 8, 52⟩,
  ⟨85, 80, 8, 8, 54⟩,
  ⟨85, 84, 8, 8, 56⟩,
  ⟨86, 2, 8, 8, 36⟩,
  ⟨86, 4, 8, 8, 36⟩,
  ⟨86, 16, 8, 6, 36⟩,
  ⟨86, 18, 8, 8, 52⟩,
  ⟨86, 20, 8, 8, 54⟩,
  ⟨86, 64, 8, 6, 36⟩,
  ⟨86, 66, 8, 8, 54⟩,
  ⟨86, 68, 8, 8, 52⟩,
  ⟨86, 80, 8, 8, 52⟩,
  ⟨86, 82, 8, 8, 56⟩,
  ⟨86, 84, 8, 8, 56⟩,
  ⟨87, 1, 8, 8, 44⟩,
  ⟨87, 2, 8, 8, 44⟩,
  ⟨87, 4, 8, 6, 44⟩,
  ⟨87, 5, 6, 8, 70⟩,
  ⟨87, 16, 8, 4, 42⟩,
  ⟨87, 17, 8, 8, 68⟩,
  ⟨87, 18, 8, 8, 68⟩,
  ⟨87, 20, 8, 6, 68⟩,
  ⟨87, 21, 6, 8, 80⟩,
  ⟨87, 64, 8, 6, 44⟩,
  ⟨87, 66, 6, 8, 70⟩,
  ⟨87, 68, 8, 8, 68⟩,
  ⟨87, 80, 8, 6, 68⟩,
  ⟨87, 82, 6, 8, 80⟩,
  ⟨87, 84, 8, 8, 78⟩,
  ⟨88, 8, 8, 10, 28⟩,
  ⟨88, 16, 8, 8, 30⟩,
  ⟨88, 64, 10, 8, 28⟩,
  ⟨88, 72, 8, 10, 38⟩,
  ⟨88, 80, 8, 10, 40⟩,
  ⟨89, 1, 8, 8, 36⟩,
  ⟨89, 8, 8, 8, 36⟩,
  ⟨89, 9, 6, 10, 52⟩,
  ⟨89, 16, 8, 8, 36⟩,
  ⟨89, 17, 8, 8, 54⟩,
  ⟨89, 64, 8, 8, 36⟩,
  ⟨89, 72, 8, 8, 54⟩,
  ⟨89, 80, 8, 8, 56⟩,
  ⟨90, 2, 8, 6, 36⟩,
  ⟨90, 8, 8, 8, 36⟩,
  ⟨90, 10, 8, 8, 54⟩,
  ⟨90, 16, 8, 8, 36⟩,
  ⟨90, 18, 8, 8, 52⟩,
  ⟨90, 64, 8, 6, 36⟩,
  ⟨90, 66, 8, 8, 52⟩,
  ⟨90, 72, 8, 8, 52⟩,
  ⟨90, 74, 8, 8, 56⟩,
  ⟨90, 80, 8, 8, 54⟩,
  ⟨90, 82, 8, 8, 56⟩,
  ⟨91, 1, 6, 8, 42⟩,
  ⟨91, 2, 8, 6, 42⟩,
  ⟨91, 8, 8, 6, 42⟩,
  ⟨91, 9, 6, 8, 62⟩,
  ⟨91, 10, 8, 8, 68⟩,
  ⟨91, 16, 8, 6, 42⟩,
  ⟨91, 17, 6, 8, 62⟩,
  ⟨91, 18, 8, 8, 66⟩,
  ⟨91, 64, 8, 6, 42⟩,
  ⟨91, 66, 8, 8, 66⟩,
  ⟨91, 72, 8, 8, 66⟩,
  ⟨91, 74, 6, 8, 78⟩,
  ⟨91, 80, 8, 8, 68⟩,
  ⟨91, 82, 6, 8, 78⟩]

theorem erdos1011PriceS9A5L7Range85Keys : erdos1011PriceS9A5L7Range85Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range85Domain 85 7 := by decide +kernel

theorem erdos1011PriceS9A5L7Range85Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range85Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range85 {R J : Nat}
    (hR : 85 ≤ R ∧ R < 92) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range85Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range85Keys erdos1011PriceS9A5L7Range85Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range85
