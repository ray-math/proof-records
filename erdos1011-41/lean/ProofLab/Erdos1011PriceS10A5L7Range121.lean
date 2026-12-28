import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range121Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range121Table : List Erdos1011PriceWitness := [
  ⟨121, 1, 10, 8, 50⟩,
  ⟨121, 8, 10, 8, 50⟩,
  ⟨121, 9, 8, 10, 80⟩,
  ⟨121, 16, 10, 10, 50⟩,
  ⟨121, 17, 8, 10, 78⟩,
  ⟨121, 32, 10, 10, 50⟩,
  ⟨121, 33, 8, 10, 78⟩,
  ⟨121, 40, 8, 10, 78⟩,
  ⟨121, 41, 8, 10, 86⟩,
  ⟨121, 64, 10, 10, 50⟩,
  ⟨121, 72, 8, 10, 78⟩,
  ⟨121, 80, 8, 10, 76⟩,
  ⟨122, 2, 10, 6, 48⟩,
  ⟨122, 8, 10, 8, 50⟩,
  ⟨122, 10, 10, 8, 80⟩,
  ⟨122, 16, 10, 10, 50⟩,
  ⟨122, 18, 10, 10, 80⟩,
  ⟨122, 32, 10, 10, 50⟩,
  ⟨122, 34, 10, 10, 80⟩,
  ⟨122, 40, 8, 10, 80⟩,
  ⟨122, 42, 8, 10, 90⟩,
  ⟨122, 64, 10, 8, 50⟩,
  ⟨122, 66, 10, 8, 80⟩,
  ⟨122, 72, 10, 10, 80⟩,
  ⟨122, 74, 10, 10, 90⟩,
  ⟨122, 80, 8, 10, 80⟩,
  ⟨122, 82, 8, 10, 90⟩,
  ⟨123, 1, 8, 8, 56⟩,
  ⟨123, 2, 8, 6, 56⟩,
  ⟨123, 8, 8, 6, 56⟩,
  ⟨123, 9, 8, 8, 90⟩,
  ⟨123, 10, 8, 8, 90⟩,
  ⟨123, 16, 8, 8, 56⟩,
  ⟨123, 17, 8, 10, 88⟩,
  ⟨123, 18, 8, 8, 90⟩,
  ⟨123, 32, 8, 8, 56⟩,
  ⟨123, 33, 8, 10, 88⟩,
  ⟨123, 34, 8, 8, 90⟩,
  ⟨123, 40, 8, 8, 90⟩,
  ⟨123, 41, 8, 10, 106⟩,
  ⟨123, 42, 8, 10, 108⟩,
  ⟨123, 64, 8, 8, 56⟩,
  ⟨123, 66, 8, 8, 90⟩,
  ⟨123, 72, 8, 8, 90⟩,
  ⟨123, 74, 8, 10, 108⟩,
  ⟨123, 80, 8, 10, 88⟩,
  ⟨123, 82, 8, 10, 106⟩,
  ⟨124, 4, 10, 8, 50⟩,
  ⟨124, 8, 10, 10, 50⟩,
  ⟨124, 16, 10, 10, 50⟩,
  ⟨124, 20, 8, 10, 78⟩,
  ⟨124, 32, 10, 10, 50⟩,
  ⟨124, 36, 8, 10, 78⟩,
  ⟨124, 40, 8, 10, 76⟩,
  ⟨124, 64, 10, 8, 50⟩,
  ⟨124, 68, 8, 10, 80⟩,
  ⟨124, 72, 8, 10, 78⟩,
  ⟨124, 80, 8, 10, 78⟩,
  ⟨124, 84, 8, 10, 86⟩,
  ⟨125, 1, 8, 6, 56⟩,
  ⟨125, 4, 8, 6, 56⟩,
  ⟨125, 5, 8, 8, 90⟩,
  ⟨125, 8, 8, 8, 56⟩,
  ⟨125, 9, 8, 8, 90⟩,
  ⟨125, 16, 8, 8, 56⟩,
  ⟨125, 17, 8, 8, 90⟩,
  ⟨125, 20, 8, 8, 90⟩,
  ⟨125, 21, 8, 10, 108⟩,
  ⟨125, 32, 8, 8, 56⟩,
  ⟨125, 33, 8, 8, 90⟩,
  ⟨125, 36, 8, 8, 90⟩,
  ⟨125, 37, 8, 10, 108⟩,
  ⟨125, 40, 8, 10, 88⟩,
  ⟨125, 41, 8, 10, 106⟩,
  ⟨125, 64, 8, 8, 56⟩,
  ⟨125, 68, 8, 8, 90⟩,
  ⟨125, 72, 8, 10, 88⟩,
  ⟨125, 80, 8, 10, 88⟩,
  ⟨125, 84, 8, 10, 106⟩]

theorem erdos1011PriceS10A5L7Range121Keys : erdos1011PriceS10A5L7Range121Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range121Domain 121 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range121Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range121Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range121 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range121Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range121Keys erdos1011PriceS10A5L7Range121Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range121
