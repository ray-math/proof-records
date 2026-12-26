import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange85Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange85Table : List Erdos1011PriceWitness := [
  ⟨85, 1, 10, 10, 44⟩,
  ⟨85, 4, 10, 8, 44⟩,
  ⟨85, 5, 10, 10, 66⟩,
  ⟨85, 16, 10, 8, 44⟩,
  ⟨85, 17, 10, 10, 64⟩,
  ⟨85, 20, 10, 10, 64⟩,
  ⟨85, 21, 10, 10, 68⟩,
  ⟨85, 64, 10, 10, 44⟩,
  ⟨85, 68, 10, 10, 64⟩,
  ⟨85, 80, 10, 10, 66⟩,
  ⟨85, 84, 10, 10, 68⟩,
  ⟨86, 2, 10, 10, 44⟩,
  ⟨86, 4, 10, 10, 44⟩,
  ⟨86, 16, 10, 8, 44⟩,
  ⟨86, 18, 10, 10, 64⟩,
  ⟨86, 20, 10, 10, 66⟩,
  ⟨86, 64, 10, 8, 44⟩,
  ⟨86, 66, 10, 10, 66⟩,
  ⟨86, 68, 10, 10, 64⟩,
  ⟨86, 80, 10, 10, 64⟩,
  ⟨86, 82, 10, 10, 68⟩,
  ⟨86, 84, 10, 10, 68⟩,
  ⟨87, 1, 10, 10, 54⟩,
  ⟨87, 2, 10, 10, 54⟩,
  ⟨87, 4, 10, 8, 54⟩,
  ⟨87, 5, 10, 10, 86⟩,
  ⟨87, 16, 10, 6, 52⟩,
  ⟨87, 17, 10, 10, 84⟩,
  ⟨87, 18, 10, 10, 84⟩,
  ⟨87, 20, 10, 8, 84⟩,
  ⟨87, 21, 10, 10, 98⟩,
  ⟨87, 64, 10, 8, 54⟩,
  ⟨87, 66, 10, 10, 86⟩,
  ⟨87, 68, 10, 10, 84⟩,
  ⟨87, 80, 10, 8, 84⟩,
  ⟨87, 82, 10, 10, 98⟩,
  ⟨87, 84, 10, 10, 96⟩,
  ⟨88, 8, 10, 12, 34⟩,
  ⟨88, 16, 10, 10, 36⟩,
  ⟨88, 64, 10, 10, 36⟩,
  ⟨88, 72, 10, 12, 46⟩,
  ⟨88, 80, 10, 12, 48⟩,
  ⟨89, 1, 10, 10, 44⟩,
  ⟨89, 8, 10, 10, 44⟩,
  ⟨89, 9, 8, 12, 64⟩,
  ⟨89, 16, 10, 10, 44⟩,
  ⟨89, 17, 10, 10, 66⟩,
  ⟨89, 64, 10, 10, 44⟩,
  ⟨89, 72, 10, 10, 66⟩,
  ⟨89, 80, 10, 10, 68⟩,
  ⟨90, 2, 10, 8, 44⟩,
  ⟨90, 8, 10, 10, 44⟩,
  ⟨90, 10, 10, 10, 66⟩,
  ⟨90, 16, 10, 10, 44⟩,
  ⟨90, 18, 10, 10, 64⟩,
  ⟨90, 64, 10, 8, 44⟩,
  ⟨90, 66, 10, 10, 64⟩,
  ⟨90, 72, 10, 10, 64⟩,
  ⟨90, 74, 10, 10, 68⟩,
  ⟨90, 80, 10, 10, 66⟩,
  ⟨90, 82, 10, 10, 68⟩,
  ⟨91, 1, 8, 10, 52⟩,
  ⟨91, 2, 10, 8, 52⟩,
  ⟨91, 8, 10, 8, 52⟩,
  ⟨91, 9, 8, 10, 78⟩,
  ⟨91, 10, 10, 10, 84⟩,
  ⟨91, 16, 10, 8, 52⟩,
  ⟨91, 17, 8, 10, 78⟩,
  ⟨91, 18, 10, 10, 82⟩,
  ⟨91, 64, 10, 8, 52⟩,
  ⟨91, 66, 10, 10, 82⟩,
  ⟨91, 72, 10, 10, 82⟩,
  ⟨91, 74, 10, 10, 96⟩,
  ⟨91, 80, 10, 10, 84⟩,
  ⟨91, 82, 10, 10, 96⟩]

theorem erdos1011PriceS10A6L7EdgeRange85Keys : erdos1011PriceS10A6L7EdgeRange85Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange85Domain 85 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange85Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange85Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange85 {R J : Nat}
    (hR : 85 ≤ R ∧ R < 92) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange85Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange85Keys erdos1011PriceS10A6L7EdgeRange85Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange85
