import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange83Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 10, 10, 40⟩,
  ⟨83, 2, 10, 8, 40⟩,
  ⟨83, 16, 10, 8, 40⟩,
  ⟨83, 18, 8, 10, 60⟩,
  ⟨83, 64, 10, 10, 40⟩,
  ⟨83, 65, 8, 10, 60⟩,
  ⟨83, 66, 8, 10, 60⟩,
  ⟨83, 80, 8, 10, 60⟩,
  ⟨83, 82, 8, 10, 64⟩,
  ⟨84, 4, 10, 8, 34⟩,
  ⟨84, 16, 10, 8, 34⟩,
  ⟨84, 20, 10, 10, 44⟩,
  ⟨84, 64, 8, 12, 32⟩,
  ⟨84, 68, 8, 12, 42⟩,
  ⟨84, 80, 8, 12, 42⟩,
  ⟨84, 84, 0, 12, 36⟩,
  ⟨85, 1, 10, 8, 42⟩,
  ⟨85, 4, 10, 6, 40⟩,
  ⟨85, 5, 10, 8, 62⟩,
  ⟨85, 16, 10, 8, 42⟩,
  ⟨85, 20, 10, 8, 62⟩,
  ⟨85, 64, 8, 10, 40⟩,
  ⟨85, 65, 8, 10, 58⟩,
  ⟨85, 68, 8, 10, 58⟩,
  ⟨85, 69, 8, 10, 62⟩,
  ⟨85, 80, 8, 10, 58⟩,
  ⟨85, 84, 8, 10, 62⟩,
  ⟨86, 2, 10, 8, 42⟩,
  ⟨86, 4, 10, 8, 42⟩,
  ⟨86, 16, 10, 6, 40⟩,
  ⟨86, 18, 10, 8, 62⟩,
  ⟨86, 20, 10, 8, 62⟩,
  ⟨86, 64, 8, 10, 40⟩,
  ⟨86, 66, 8, 10, 58⟩,
  ⟨86, 68, 8, 10, 58⟩,
  ⟨86, 80, 8, 10, 58⟩,
  ⟨86, 82, 8, 10, 62⟩,
  ⟨86, 84, 8, 10, 62⟩,
  ⟨87, 1, 8, 8, 46⟩,
  ⟨87, 2, 8, 8, 46⟩,
  ⟨87, 4, 8, 6, 46⟩,
  ⟨87, 5, 8, 8, 72⟩,
  ⟨87, 16, 8, 6, 46⟩,
  ⟨87, 18, 8, 8, 72⟩,
  ⟨87, 20, 8, 8, 72⟩,
  ⟨87, 64, 8, 8, 46⟩,
  ⟨87, 65, 8, 10, 72⟩,
  ⟨87, 66, 8, 10, 72⟩,
  ⟨87, 68, 8, 8, 72⟩,
  ⟨87, 69, 6, 10, 84⟩,
  ⟨87, 80, 8, 8, 72⟩,
  ⟨87, 82, 6, 10, 84⟩,
  ⟨87, 84, 8, 10, 84⟩,
  ⟨88, 8, 10, 10, 32⟩,
  ⟨88, 16, 10, 10, 32⟩,
  ⟨88, 64, 10, 10, 32⟩,
  ⟨88, 72, 8, 12, 44⟩,
  ⟨88, 80, 8, 12, 44⟩,
  ⟨89, 1, 10, 8, 40⟩,
  ⟨89, 8, 10, 8, 40⟩,
  ⟨89, 9, 8, 10, 60⟩,
  ⟨89, 16, 10, 10, 40⟩,
  ⟨89, 64, 10, 10, 40⟩,
  ⟨89, 65, 8, 10, 60⟩,
  ⟨89, 72, 8, 10, 60⟩,
  ⟨89, 73, 8, 10, 64⟩,
  ⟨89, 80, 8, 10, 60⟩,
  ⟨90, 2, 10, 6, 40⟩,
  ⟨90, 8, 10, 8, 42⟩,
  ⟨90, 10, 10, 8, 62⟩,
  ⟨90, 16, 10, 8, 42⟩,
  ⟨90, 18, 10, 8, 62⟩,
  ⟨90, 64, 8, 10, 40⟩,
  ⟨90, 66, 8, 10, 58⟩,
  ⟨90, 72, 8, 10, 58⟩,
  ⟨90, 74, 8, 10, 62⟩,
  ⟨90, 80, 8, 10, 58⟩,
  ⟨90, 82, 8, 10, 62⟩]

theorem erdos1011PriceS9A6L5EdgeRange83Keys : erdos1011PriceS9A6L5EdgeRange83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange83Domain 83 8 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange83Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange83Keys erdos1011PriceS9A6L5EdgeRange83Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange83
