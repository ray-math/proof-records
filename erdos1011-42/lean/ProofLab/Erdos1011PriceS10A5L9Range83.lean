import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range83Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 8, 10, 38⟩,
  ⟨83, 2, 8, 10, 38⟩,
  ⟨83, 16, 10, 8, 38⟩,
  ⟨83, 17, 8, 10, 56⟩,
  ⟨83, 18, 8, 8, 56⟩,
  ⟨83, 64, 10, 8, 38⟩,
  ⟨83, 65, 8, 8, 56⟩,
  ⟨83, 66, 8, 10, 56⟩,
  ⟨83, 80, 8, 8, 58⟩,
  ⟨83, 81, 8, 10, 58⟩,
  ⟨83, 82, 8, 10, 58⟩,
  ⟨84, 4, 8, 8, 28⟩,
  ⟨84, 16, 8, 8, 28⟩,
  ⟨84, 20, 8, 8, 38⟩,
  ⟨84, 64, 8, 8, 28⟩,
  ⟨84, 68, 8, 8, 36⟩,
  ⟨84, 80, 8, 8, 38⟩,
  ⟨84, 84, 0, 10, 30⟩,
  ⟨85, 1, 8, 8, 36⟩,
  ⟨85, 4, 8, 8, 36⟩,
  ⟨85, 5, 8, 8, 54⟩,
  ⟨85, 16, 8, 8, 36⟩,
  ⟨85, 17, 8, 8, 52⟩,
  ⟨85, 20, 8, 8, 52⟩,
  ⟨85, 21, 8, 8, 56⟩,
  ⟨85, 64, 8, 8, 36⟩,
  ⟨85, 65, 6, 8, 52⟩,
  ⟨85, 68, 8, 8, 52⟩,
  ⟨85, 69, 6, 8, 52⟩,
  ⟨85, 80, 8, 8, 54⟩,
  ⟨85, 81, 6, 8, 52⟩,
  ⟨85, 84, 8, 8, 56⟩,
  ⟨85, 85, 0, 10, 40⟩,
  ⟨86, 2, 8, 10, 36⟩,
  ⟨86, 4, 8, 8, 38⟩,
  ⟨86, 16, 8, 6, 38⟩,
  ⟨86, 18, 8, 8, 54⟩,
  ⟨86, 20, 8, 8, 56⟩,
  ⟨86, 64, 8, 8, 38⟩,
  ⟨86, 66, 8, 10, 54⟩,
  ⟨86, 68, 8, 8, 54⟩,
  ⟨86, 80, 8, 8, 54⟩,
  ⟨86, 82, 8, 10, 56⟩,
  ⟨86, 84, 8, 10, 58⟩,
  ⟨87, 1, 8, 8, 46⟩,
  ⟨87, 2, 8, 10, 44⟩,
  ⟨87, 4, 8, 8, 46⟩,
  ⟨87, 5, 8, 8, 72⟩,
  ⟨87, 16, 8, 6, 44⟩,
  ⟨87, 17, 8, 8, 70⟩,
  ⟨87, 18, 8, 8, 70⟩,
  ⟨87, 20, 8, 8, 70⟩,
  ⟨87, 21, 8, 8, 82⟩,
  ⟨87, 64, 8, 6, 46⟩,
  ⟨87, 65, 8, 8, 70⟩,
  ⟨87, 66, 8, 10, 70⟩,
  ⟨87, 68, 8, 8, 70⟩,
  ⟨87, 69, 8, 8, 80⟩,
  ⟨87, 80, 8, 6, 70⟩,
  ⟨87, 81, 8, 8, 78⟩,
  ⟨87, 82, 8, 10, 80⟩,
  ⟨87, 84, 8, 8, 80⟩,
  ⟨87, 85, 8, 10, 76⟩,
  ⟨88, 8, 8, 10, 28⟩,
  ⟨88, 16, 10, 8, 30⟩,
  ⟨88, 64, 10, 8, 28⟩,
  ⟨88, 72, 8, 10, 38⟩,
  ⟨88, 80, 10, 10, 40⟩,
  ⟨89, 1, 8, 8, 38⟩,
  ⟨89, 8, 8, 10, 36⟩,
  ⟨89, 9, 8, 10, 52⟩,
  ⟨89, 16, 8, 8, 38⟩,
  ⟨89, 17, 8, 8, 56⟩,
  ⟨89, 64, 8, 8, 38⟩,
  ⟨89, 65, 8, 8, 54⟩,
  ⟨89, 72, 8, 10, 54⟩,
  ⟨89, 73, 8, 10, 54⟩,
  ⟨89, 80, 8, 8, 58⟩,
  ⟨89, 81, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range83Keys : erdos1011PriceS10A5L9Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range83Domain 83 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 90) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range83Keys erdos1011PriceS10A5L9Range83Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range83
