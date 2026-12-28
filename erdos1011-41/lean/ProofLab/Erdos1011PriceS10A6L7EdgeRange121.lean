import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange121Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange121Table : List Erdos1011PriceWitness := [
  ⟨121, 1, 10, 8, 50⟩,
  ⟨121, 8, 10, 8, 50⟩,
  ⟨121, 9, 8, 10, 80⟩,
  ⟨121, 16, 10, 10, 50⟩,
  ⟨121, 17, 8, 10, 80⟩,
  ⟨121, 32, 10, 10, 50⟩,
  ⟨121, 33, 8, 10, 80⟩,
  ⟨121, 40, 8, 10, 80⟩,
  ⟨121, 41, 8, 10, 92⟩,
  ⟨121, 64, 10, 10, 50⟩,
  ⟨121, 72, 8, 10, 80⟩,
  ⟨121, 80, 8, 10, 80⟩,
  ⟨122, 2, 10, 6, 52⟩,
  ⟨122, 8, 10, 8, 54⟩,
  ⟨122, 10, 10, 8, 84⟩,
  ⟨122, 16, 10, 10, 54⟩,
  ⟨122, 18, 10, 10, 84⟩,
  ⟨122, 32, 10, 10, 54⟩,
  ⟨122, 34, 10, 10, 84⟩,
  ⟨122, 40, 10, 10, 86⟩,
  ⟨122, 42, 10, 10, 98⟩,
  ⟨122, 64, 10, 8, 54⟩,
  ⟨122, 66, 10, 8, 84⟩,
  ⟨122, 72, 10, 10, 84⟩,
  ⟨122, 74, 10, 10, 96⟩,
  ⟨122, 80, 10, 10, 86⟩,
  ⟨122, 82, 10, 10, 98⟩,
  ⟨123, 1, 8, 8, 56⟩,
  ⟨123, 2, 8, 6, 56⟩,
  ⟨123, 8, 8, 6, 56⟩,
  ⟨123, 9, 8, 8, 90⟩,
  ⟨123, 10, 8, 8, 90⟩,
  ⟨123, 16, 8, 8, 56⟩,
  ⟨123, 17, 8, 10, 90⟩,
  ⟨123, 18, 8, 8, 90⟩,
  ⟨123, 32, 8, 8, 56⟩,
  ⟨123, 33, 8, 10, 90⟩,
  ⟨123, 34, 8, 8, 90⟩,
  ⟨123, 40, 8, 8, 90⟩,
  ⟨123, 41, 8, 10, 110⟩,
  ⟨123, 42, 8, 10, 110⟩,
  ⟨123, 64, 8, 8, 56⟩,
  ⟨123, 66, 8, 8, 90⟩,
  ⟨123, 72, 8, 8, 90⟩,
  ⟨123, 74, 8, 10, 110⟩,
  ⟨123, 80, 8, 10, 90⟩,
  ⟨123, 82, 8, 10, 110⟩,
  ⟨124, 4, 10, 8, 50⟩,
  ⟨124, 8, 10, 10, 50⟩,
  ⟨124, 16, 10, 10, 50⟩,
  ⟨124, 20, 8, 10, 80⟩,
  ⟨124, 32, 10, 10, 50⟩,
  ⟨124, 36, 8, 10, 80⟩,
  ⟨124, 40, 8, 10, 80⟩,
  ⟨124, 64, 10, 8, 50⟩,
  ⟨124, 68, 8, 10, 80⟩,
  ⟨124, 72, 8, 10, 80⟩,
  ⟨124, 80, 8, 10, 80⟩,
  ⟨124, 84, 8, 10, 92⟩,
  ⟨125, 1, 8, 6, 56⟩,
  ⟨125, 4, 8, 6, 56⟩,
  ⟨125, 5, 8, 8, 90⟩,
  ⟨125, 8, 8, 8, 56⟩,
  ⟨125, 9, 8, 8, 90⟩,
  ⟨125, 16, 8, 8, 56⟩,
  ⟨125, 17, 8, 8, 90⟩,
  ⟨125, 20, 8, 8, 90⟩,
  ⟨125, 21, 8, 10, 110⟩,
  ⟨125, 32, 8, 8, 56⟩,
  ⟨125, 33, 8, 8, 90⟩,
  ⟨125, 36, 8, 8, 90⟩,
  ⟨125, 37, 8, 10, 110⟩,
  ⟨125, 40, 8, 10, 90⟩,
  ⟨125, 41, 8, 10, 110⟩,
  ⟨125, 64, 8, 8, 56⟩,
  ⟨125, 68, 8, 8, 90⟩,
  ⟨125, 72, 8, 10, 90⟩,
  ⟨125, 80, 8, 10, 90⟩,
  ⟨125, 84, 8, 10, 110⟩]

theorem erdos1011PriceS10A6L7EdgeRange121Keys : erdos1011PriceS10A6L7EdgeRange121Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange121Domain 121 5 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange121Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange121Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange121 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange121Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange121Keys erdos1011PriceS10A6L7EdgeRange121Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange121
