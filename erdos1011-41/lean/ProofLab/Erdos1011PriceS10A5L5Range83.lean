import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range83Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range83Table : List Erdos1011PriceWitness := [
  ⟨83, 1, 10, 10, 40⟩,
  ⟨83, 2, 10, 10, 40⟩,
  ⟨83, 16, 10, 10, 40⟩,
  ⟨83, 18, 10, 10, 60⟩,
  ⟨83, 64, 10, 10, 40⟩,
  ⟨83, 65, 10, 10, 60⟩,
  ⟨83, 66, 10, 10, 60⟩,
  ⟨83, 80, 10, 10, 60⟩,
  ⟨83, 82, 10, 10, 60⟩,
  ⟨84, 4, 10, 10, 30⟩,
  ⟨84, 16, 10, 10, 30⟩,
  ⟨84, 20, 10, 10, 40⟩,
  ⟨84, 64, 10, 10, 30⟩,
  ⟨84, 68, 10, 10, 40⟩,
  ⟨84, 80, 10, 10, 40⟩,
  ⟨84, 84, 0, 10, 30⟩,
  ⟨85, 1, 10, 10, 40⟩,
  ⟨85, 4, 10, 8, 40⟩,
  ⟨85, 5, 10, 10, 60⟩,
  ⟨85, 16, 10, 10, 40⟩,
  ⟨85, 20, 10, 10, 60⟩,
  ⟨85, 64, 10, 10, 40⟩,
  ⟨85, 65, 10, 10, 60⟩,
  ⟨85, 68, 10, 10, 60⟩,
  ⟨85, 69, 10, 10, 60⟩,
  ⟨85, 80, 10, 10, 60⟩,
  ⟨85, 84, 10, 10, 60⟩,
  ⟨86, 2, 10, 10, 40⟩,
  ⟨86, 4, 10, 10, 40⟩,
  ⟨86, 16, 10, 8, 40⟩,
  ⟨86, 18, 10, 10, 60⟩,
  ⟨86, 20, 10, 10, 60⟩,
  ⟨86, 64, 10, 10, 40⟩,
  ⟨86, 66, 10, 10, 60⟩,
  ⟨86, 68, 10, 10, 60⟩,
  ⟨86, 80, 10, 10, 60⟩,
  ⟨86, 82, 10, 10, 60⟩,
  ⟨86, 84, 10, 10, 60⟩,
  ⟨87, 1, 10, 10, 50⟩,
  ⟨87, 2, 10, 10, 50⟩,
  ⟨87, 4, 10, 8, 50⟩,
  ⟨87, 5, 10, 10, 80⟩,
  ⟨87, 16, 10, 8, 50⟩,
  ⟨87, 18, 10, 10, 80⟩,
  ⟨87, 20, 10, 10, 80⟩,
  ⟨87, 64, 10, 10, 50⟩,
  ⟨87, 65, 10, 10, 80⟩,
  ⟨87, 66, 10, 10, 80⟩,
  ⟨87, 68, 10, 10, 80⟩,
  ⟨87, 69, 8, 10, 90⟩,
  ⟨87, 80, 10, 10, 80⟩,
  ⟨87, 82, 8, 10, 90⟩,
  ⟨87, 84, 10, 10, 90⟩,
  ⟨88, 8, 10, 10, 30⟩,
  ⟨88, 16, 10, 10, 30⟩,
  ⟨88, 64, 10, 10, 30⟩,
  ⟨88, 72, 10, 10, 40⟩,
  ⟨88, 80, 10, 10, 40⟩,
  ⟨89, 1, 10, 10, 40⟩,
  ⟨89, 8, 10, 10, 40⟩,
  ⟨89, 9, 10, 10, 60⟩,
  ⟨89, 16, 10, 10, 40⟩,
  ⟨89, 64, 10, 10, 40⟩,
  ⟨89, 65, 10, 10, 60⟩,
  ⟨89, 72, 10, 10, 60⟩,
  ⟨89, 73, 10, 10, 60⟩,
  ⟨89, 80, 10, 10, 60⟩,
  ⟨90, 2, 10, 8, 40⟩,
  ⟨90, 8, 10, 10, 40⟩,
  ⟨90, 10, 10, 10, 60⟩,
  ⟨90, 16, 10, 10, 40⟩,
  ⟨90, 18, 10, 10, 60⟩,
  ⟨90, 64, 10, 10, 40⟩,
  ⟨90, 66, 10, 10, 60⟩,
  ⟨90, 72, 10, 10, 60⟩,
  ⟨90, 74, 10, 10, 60⟩,
  ⟨90, 80, 10, 10, 60⟩,
  ⟨90, 82, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L5Range83Keys : erdos1011PriceS10A5L5Range83Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range83Domain 83 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range83Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range83Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range83 {R J : Nat}
    (hR : 83 ≤ R ∧ R < 91) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range83Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range83Keys erdos1011PriceS10A5L5Range83Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range83
