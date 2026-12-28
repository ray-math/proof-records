import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange83Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 10, 12, 50⟩,
  ⟨83, 2, 10, 10, 52⟩,
  ⟨83, 16, 10, 10, 52⟩,
  ⟨83, 18, 10, 12, 72⟩,
  ⟨83, 64, 10, 12, 50⟩,
  ⟨83, 65, 10, 12, 68⟩,
  ⟨83, 66, 10, 12, 70⟩,
  ⟨83, 80, 10, 12, 70⟩,
  ⟨83, 82, 10, 12, 70⟩,
  ⟨84, 4, 10, 10, 56⟩,
  ⟨84, 16, 10, 10, 56⟩,
  ⟨84, 20, 10, 12, 66⟩,
  ⟨84, 64, 10, 12, 36⟩,
  ⟨84, 68, 10, 12, 46⟩,
  ⟨84, 80, 10, 12, 46⟩,
  ⟨84, 84, 0, 12, 36⟩,
  ⟨85, 1, 10, 10, 56⟩,
  ⟨85, 4, 10, 8, 56⟩,
  ⟨85, 5, 10, 10, 78⟩,
  ⟨85, 16, 10, 10, 56⟩,
  ⟨85, 20, 10, 10, 78⟩,
  ⟨85, 64, 10, 12, 46⟩,
  ⟨85, 65, 10, 12, 66⟩,
  ⟨85, 68, 10, 12, 68⟩,
  ⟨85, 69, 10, 12, 68⟩,
  ⟨85, 80, 10, 12, 66⟩,
  ⟨85, 84, 10, 12, 68⟩,
  ⟨86, 2, 10, 10, 56⟩,
  ⟨86, 4, 10, 10, 56⟩,
  ⟨86, 16, 10, 8, 56⟩,
  ⟨86, 18, 10, 10, 78⟩,
  ⟨86, 20, 10, 10, 78⟩,
  ⟨86, 64, 10, 12, 46⟩,
  ⟨86, 66, 10, 12, 66⟩,
  ⟨86, 68, 10, 12, 66⟩,
  ⟨86, 80, 10, 12, 68⟩,
  ⟨86, 82, 10, 12, 68⟩,
  ⟨86, 84, 10, 12, 68⟩,
  ⟨87, 1, 10, 10, 56⟩,
  ⟨87, 2, 10, 10, 56⟩,
  ⟨87, 4, 10, 8, 56⟩,
  ⟨87, 5, 10, 10, 88⟩,
  ⟨87, 16, 10, 8, 56⟩,
  ⟨87, 18, 10, 10, 88⟩,
  ⟨87, 20, 10, 10, 88⟩,
  ⟨87, 64, 10, 10, 56⟩,
  ⟨87, 65, 10, 12, 86⟩,
  ⟨87, 66, 10, 12, 86⟩,
  ⟨87, 68, 10, 10, 88⟩,
  ⟨87, 69, 10, 12, 98⟩,
  ⟨87, 80, 10, 10, 88⟩,
  ⟨87, 82, 10, 12, 98⟩,
  ⟨87, 84, 10, 12, 100⟩,
  ⟨88, 8, 10, 12, 50⟩,
  ⟨88, 16, 10, 12, 50⟩,
  ⟨88, 64, 10, 12, 40⟩,
  ⟨88, 72, 10, 12, 48⟩,
  ⟨88, 80, 10, 12, 48⟩,
  ⟨89, 1, 10, 10, 52⟩,
  ⟨89, 8, 10, 10, 52⟩,
  ⟨89, 9, 10, 12, 72⟩,
  ⟨89, 16, 10, 12, 50⟩,
  ⟨89, 64, 10, 12, 50⟩,
  ⟨89, 65, 10, 12, 70⟩,
  ⟨89, 72, 10, 12, 70⟩,
  ⟨89, 73, 10, 12, 70⟩,
  ⟨89, 80, 10, 12, 68⟩,
  ⟨90, 2, 10, 8, 56⟩,
  ⟨90, 8, 10, 10, 56⟩,
  ⟨90, 10, 10, 10, 78⟩,
  ⟨90, 16, 10, 10, 56⟩,
  ⟨90, 18, 10, 10, 78⟩,
  ⟨90, 64, 10, 12, 46⟩,
  ⟨90, 66, 10, 12, 68⟩,
  ⟨90, 72, 10, 12, 66⟩,
  ⟨90, 74, 10, 12, 68⟩,
  ⟨90, 80, 10, 12, 66⟩,
  ⟨90, 82, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange83Keys : erdos1011PriceS10A6L5StarRange83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange83Domain 83 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange83Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange83Keys erdos1011PriceS10A6L5StarRange83Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange83
