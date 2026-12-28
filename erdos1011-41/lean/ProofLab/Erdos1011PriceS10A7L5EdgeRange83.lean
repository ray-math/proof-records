import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange83Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 10, 12, 50⟩,
  ⟨83, 2, 10, 10, 52⟩,
  ⟨83, 16, 10, 10, 52⟩,
  ⟨83, 18, 10, 12, 72⟩,
  ⟨83, 64, 10, 12, 50⟩,
  ⟨83, 65, 10, 12, 72⟩,
  ⟨83, 66, 10, 12, 72⟩,
  ⟨83, 80, 10, 12, 72⟩,
  ⟨83, 82, 10, 12, 76⟩,
  ⟨84, 4, 10, 10, 64⟩,
  ⟨84, 16, 10, 10, 64⟩,
  ⟨84, 20, 10, 12, 74⟩,
  ⟨84, 64, 10, 14, 38⟩,
  ⟨84, 68, 10, 14, 50⟩,
  ⟨84, 80, 10, 14, 50⟩,
  ⟨84, 84, 0, 14, 42⟩,
  ⟨85, 1, 10, 10, 60⟩,
  ⟨85, 4, 10, 8, 60⟩,
  ⟨85, 5, 10, 10, 82⟩,
  ⟨85, 16, 10, 10, 60⟩,
  ⟨85, 20, 10, 10, 82⟩,
  ⟨85, 64, 10, 12, 48⟩,
  ⟨85, 65, 10, 12, 70⟩,
  ⟨85, 68, 10, 12, 70⟩,
  ⟨85, 69, 10, 12, 74⟩,
  ⟨85, 80, 10, 12, 70⟩,
  ⟨85, 84, 10, 12, 74⟩,
  ⟨86, 2, 10, 10, 60⟩,
  ⟨86, 4, 10, 10, 60⟩,
  ⟨86, 16, 10, 8, 60⟩,
  ⟨86, 18, 10, 10, 82⟩,
  ⟨86, 20, 10, 10, 82⟩,
  ⟨86, 64, 10, 12, 48⟩,
  ⟨86, 66, 10, 12, 70⟩,
  ⟨86, 68, 10, 12, 70⟩,
  ⟨86, 80, 10, 12, 70⟩,
  ⟨86, 82, 10, 12, 74⟩,
  ⟨86, 84, 10, 12, 74⟩,
  ⟨87, 1, 10, 10, 56⟩,
  ⟨87, 2, 10, 10, 56⟩,
  ⟨87, 4, 10, 8, 56⟩,
  ⟨87, 5, 10, 10, 88⟩,
  ⟨87, 16, 10, 8, 56⟩,
  ⟨87, 18, 10, 10, 88⟩,
  ⟨87, 20, 10, 10, 88⟩,
  ⟨87, 64, 10, 10, 56⟩,
  ⟨87, 65, 10, 12, 88⟩,
  ⟨87, 66, 10, 12, 88⟩,
  ⟨87, 68, 10, 10, 88⟩,
  ⟨87, 69, 10, 12, 102⟩,
  ⟨87, 80, 10, 10, 88⟩,
  ⟨87, 82, 10, 12, 102⟩,
  ⟨87, 84, 10, 12, 102⟩,
  ⟨88, 8, 10, 12, 54⟩,
  ⟨88, 16, 10, 12, 54⟩,
  ⟨88, 64, 10, 12, 42⟩,
  ⟨88, 72, 10, 14, 52⟩,
  ⟨88, 80, 10, 14, 52⟩,
  ⟨89, 1, 10, 10, 52⟩,
  ⟨89, 8, 10, 10, 52⟩,
  ⟨89, 9, 10, 12, 72⟩,
  ⟨89, 16, 10, 12, 50⟩,
  ⟨89, 64, 10, 12, 50⟩,
  ⟨89, 65, 10, 12, 72⟩,
  ⟨89, 72, 10, 12, 72⟩,
  ⟨89, 73, 10, 12, 76⟩,
  ⟨89, 80, 10, 12, 72⟩,
  ⟨90, 2, 10, 8, 60⟩,
  ⟨90, 8, 10, 10, 60⟩,
  ⟨90, 10, 10, 10, 82⟩,
  ⟨90, 16, 10, 10, 60⟩,
  ⟨90, 18, 10, 10, 82⟩,
  ⟨90, 64, 10, 12, 48⟩,
  ⟨90, 66, 10, 12, 70⟩,
  ⟨90, 72, 10, 12, 70⟩,
  ⟨90, 74, 10, 12, 74⟩,
  ⟨90, 80, 10, 12, 70⟩,
  ⟨90, 82, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange83Keys : erdos1011PriceS10A7L5EdgeRange83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange83Domain 83 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange83Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange83Keys erdos1011PriceS10A7L5EdgeRange83Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange83
