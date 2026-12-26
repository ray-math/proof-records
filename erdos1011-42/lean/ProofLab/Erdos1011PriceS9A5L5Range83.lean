import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range83Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 10, 10, 40⟩,
  ⟨83, 2, 10, 8, 40⟩,
  ⟨83, 16, 10, 8, 40⟩,
  ⟨83, 18, 8, 10, 60⟩,
  ⟨83, 64, 10, 10, 40⟩,
  ⟨83, 65, 8, 10, 56⟩,
  ⟨83, 66, 8, 10, 58⟩,
  ⟨83, 80, 8, 10, 58⟩,
  ⟨83, 82, 8, 10, 58⟩,
  ⟨84, 4, 10, 8, 30⟩,
  ⟨84, 16, 10, 8, 30⟩,
  ⟨84, 20, 10, 10, 40⟩,
  ⟨84, 64, 8, 10, 30⟩,
  ⟨84, 68, 8, 10, 38⟩,
  ⟨84, 80, 8, 10, 38⟩,
  ⟨84, 84, 0, 10, 30⟩,
  ⟨85, 1, 10, 8, 40⟩,
  ⟨85, 4, 10, 6, 38⟩,
  ⟨85, 5, 10, 8, 60⟩,
  ⟨85, 16, 10, 8, 40⟩,
  ⟨85, 20, 10, 8, 60⟩,
  ⟨85, 64, 8, 10, 38⟩,
  ⟨85, 65, 8, 10, 54⟩,
  ⟨85, 68, 8, 10, 56⟩,
  ⟨85, 69, 8, 10, 56⟩,
  ⟨85, 80, 8, 10, 54⟩,
  ⟨85, 84, 8, 10, 56⟩,
  ⟨86, 2, 10, 8, 40⟩,
  ⟨86, 4, 10, 8, 40⟩,
  ⟨86, 16, 10, 6, 38⟩,
  ⟨86, 18, 10, 8, 60⟩,
  ⟨86, 20, 10, 8, 60⟩,
  ⟨86, 64, 8, 10, 38⟩,
  ⟨86, 66, 8, 10, 54⟩,
  ⟨86, 68, 8, 10, 54⟩,
  ⟨86, 80, 8, 10, 56⟩,
  ⟨86, 82, 8, 10, 56⟩,
  ⟨86, 84, 8, 10, 56⟩,
  ⟨87, 1, 8, 8, 46⟩,
  ⟨87, 2, 8, 8, 46⟩,
  ⟨87, 4, 8, 6, 46⟩,
  ⟨87, 5, 8, 8, 72⟩,
  ⟨87, 16, 8, 6, 46⟩,
  ⟨87, 18, 8, 8, 72⟩,
  ⟨87, 20, 8, 8, 72⟩,
  ⟨87, 64, 8, 8, 46⟩,
  ⟨87, 65, 8, 10, 70⟩,
  ⟨87, 66, 8, 10, 70⟩,
  ⟨87, 68, 8, 8, 72⟩,
  ⟨87, 69, 6, 10, 80⟩,
  ⟨87, 80, 8, 8, 72⟩,
  ⟨87, 82, 6, 10, 80⟩,
  ⟨87, 84, 8, 10, 82⟩,
  ⟨88, 8, 10, 10, 30⟩,
  ⟨88, 16, 10, 10, 30⟩,
  ⟨88, 64, 10, 10, 30⟩,
  ⟨88, 72, 8, 10, 40⟩,
  ⟨88, 80, 8, 10, 40⟩,
  ⟨89, 1, 10, 8, 40⟩,
  ⟨89, 8, 10, 8, 40⟩,
  ⟨89, 9, 8, 10, 60⟩,
  ⟨89, 16, 10, 10, 40⟩,
  ⟨89, 64, 10, 10, 40⟩,
  ⟨89, 65, 8, 10, 58⟩,
  ⟨89, 72, 8, 10, 58⟩,
  ⟨89, 73, 8, 10, 58⟩,
  ⟨89, 80, 8, 10, 56⟩,
  ⟨90, 2, 10, 6, 38⟩,
  ⟨90, 8, 10, 8, 40⟩,
  ⟨90, 10, 10, 8, 60⟩,
  ⟨90, 16, 10, 8, 40⟩,
  ⟨90, 18, 10, 8, 60⟩,
  ⟨90, 64, 8, 10, 38⟩,
  ⟨90, 66, 8, 10, 56⟩,
  ⟨90, 72, 8, 10, 54⟩,
  ⟨90, 74, 8, 10, 56⟩,
  ⟨90, 80, 8, 10, 54⟩,
  ⟨90, 82, 8, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range83Keys : erdos1011PriceS9A5L5Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range83Domain 83 8 := by decide +kernel

theorem erdos1011PriceS9A5L5Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range83Keys erdos1011PriceS9A5L5Range83Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range83
