import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range85Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range85Table : List Erdos1011PriceWitness := [
  ⟨85, 1, 10, 10, 40⟩,
  ⟨85, 4, 10, 8, 40⟩,
  ⟨85, 5, 10, 10, 60⟩,
  ⟨85, 16, 10, 8, 40⟩,
  ⟨85, 17, 10, 10, 60⟩,
  ⟨85, 20, 10, 10, 60⟩,
  ⟨85, 21, 10, 10, 60⟩,
  ⟨85, 64, 10, 10, 40⟩,
  ⟨85, 68, 10, 10, 60⟩,
  ⟨85, 80, 10, 10, 60⟩,
  ⟨85, 84, 10, 10, 60⟩,
  ⟨86, 2, 10, 10, 40⟩,
  ⟨86, 4, 10, 10, 40⟩,
  ⟨86, 16, 10, 8, 40⟩,
  ⟨86, 18, 10, 10, 60⟩,
  ⟨86, 20, 10, 10, 60⟩,
  ⟨86, 64, 10, 8, 40⟩,
  ⟨86, 66, 10, 10, 60⟩,
  ⟨86, 68, 10, 10, 60⟩,
  ⟨86, 80, 10, 10, 60⟩,
  ⟨86, 82, 10, 10, 60⟩,
  ⟨86, 84, 10, 10, 60⟩,
  ⟨87, 1, 10, 10, 50⟩,
  ⟨87, 2, 10, 10, 50⟩,
  ⟨87, 4, 10, 8, 50⟩,
  ⟨87, 5, 8, 10, 80⟩,
  ⟨87, 16, 10, 6, 48⟩,
  ⟨87, 17, 10, 10, 80⟩,
  ⟨87, 18, 10, 10, 80⟩,
  ⟨87, 20, 10, 8, 80⟩,
  ⟨87, 21, 8, 10, 90⟩,
  ⟨87, 64, 10, 8, 50⟩,
  ⟨87, 66, 8, 10, 80⟩,
  ⟨87, 68, 10, 10, 80⟩,
  ⟨87, 80, 10, 8, 80⟩,
  ⟨87, 82, 8, 10, 90⟩,
  ⟨87, 84, 10, 10, 90⟩,
  ⟨88, 8, 10, 10, 30⟩,
  ⟨88, 16, 10, 10, 30⟩,
  ⟨88, 64, 10, 10, 30⟩,
  ⟨88, 72, 10, 10, 40⟩,
  ⟨88, 80, 10, 10, 40⟩,
  ⟨89, 1, 10, 10, 40⟩,
  ⟨89, 8, 10, 10, 40⟩,
  ⟨89, 9, 8, 10, 60⟩,
  ⟨89, 16, 10, 10, 40⟩,
  ⟨89, 17, 10, 10, 60⟩,
  ⟨89, 64, 10, 10, 40⟩,
  ⟨89, 72, 10, 10, 60⟩,
  ⟨89, 80, 10, 10, 60⟩,
  ⟨90, 2, 10, 8, 40⟩,
  ⟨90, 8, 10, 10, 40⟩,
  ⟨90, 10, 10, 10, 60⟩,
  ⟨90, 16, 10, 10, 40⟩,
  ⟨90, 18, 10, 10, 60⟩,
  ⟨90, 64, 10, 8, 40⟩,
  ⟨90, 66, 10, 10, 60⟩,
  ⟨90, 72, 10, 10, 60⟩,
  ⟨90, 74, 10, 10, 60⟩,
  ⟨90, 80, 10, 10, 60⟩,
  ⟨90, 82, 10, 10, 60⟩,
  ⟨91, 1, 8, 10, 50⟩,
  ⟨91, 2, 10, 8, 50⟩,
  ⟨91, 8, 10, 8, 50⟩,
  ⟨91, 9, 8, 10, 74⟩,
  ⟨91, 10, 10, 10, 80⟩,
  ⟨91, 16, 10, 8, 50⟩,
  ⟨91, 17, 8, 10, 74⟩,
  ⟨91, 18, 10, 10, 80⟩,
  ⟨91, 64, 10, 8, 50⟩,
  ⟨91, 66, 10, 10, 80⟩,
  ⟨91, 72, 10, 10, 80⟩,
  ⟨91, 74, 8, 10, 90⟩,
  ⟨91, 80, 10, 10, 80⟩,
  ⟨91, 82, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L7Range85Keys : erdos1011PriceS10A5L7Range85Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range85Domain 85 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range85Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range85Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range85 {R J : Nat}
    (hR : 85 ≤ R ∧ R < 92) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range85Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range85Keys erdos1011PriceS10A5L7Range85Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range85
