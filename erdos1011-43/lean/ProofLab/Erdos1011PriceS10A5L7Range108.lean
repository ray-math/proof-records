import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range108Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range108Table : List Erdos1011PriceWitness := [
  ⟨108, 4, 10, 10, 40⟩,
  ⟨108, 8, 10, 10, 40⟩,
  ⟨108, 32, 10, 10, 40⟩,
  ⟨108, 36, 10, 10, 60⟩,
  ⟨108, 40, 10, 10, 60⟩,
  ⟨108, 64, 10, 10, 40⟩,
  ⟨108, 68, 8, 10, 60⟩,
  ⟨108, 72, 10, 10, 60⟩,
  ⟨109, 1, 10, 8, 50⟩,
  ⟨109, 4, 10, 8, 50⟩,
  ⟨109, 5, 10, 10, 80⟩,
  ⟨109, 8, 10, 8, 50⟩,
  ⟨109, 9, 10, 10, 80⟩,
  ⟨109, 32, 10, 8, 50⟩,
  ⟨109, 33, 10, 10, 80⟩,
  ⟨109, 36, 10, 10, 80⟩,
  ⟨109, 37, 8, 10, 90⟩,
  ⟨109, 40, 10, 10, 80⟩,
  ⟨109, 41, 8, 10, 90⟩,
  ⟨109, 64, 8, 10, 50⟩,
  ⟨109, 68, 8, 10, 74⟩,
  ⟨109, 72, 8, 10, 74⟩,
  ⟨110, 2, 10, 8, 50⟩,
  ⟨110, 4, 8, 10, 50⟩,
  ⟨110, 8, 10, 8, 50⟩,
  ⟨110, 10, 10, 10, 80⟩,
  ⟨110, 32, 10, 8, 50⟩,
  ⟨110, 34, 10, 10, 80⟩,
  ⟨110, 36, 8, 10, 74⟩,
  ⟨110, 40, 10, 10, 80⟩,
  ⟨110, 42, 8, 10, 90⟩,
  ⟨110, 64, 10, 8, 50⟩,
  ⟨110, 66, 10, 10, 80⟩,
  ⟨110, 68, 8, 10, 74⟩,
  ⟨110, 72, 10, 10, 80⟩,
  ⟨110, 74, 8, 10, 90⟩,
  ⟨111, 1, 8, 8, 56⟩,
  ⟨111, 2, 8, 8, 56⟩,
  ⟨111, 4, 8, 8, 56⟩,
  ⟨111, 5, 8, 10, 88⟩,
  ⟨111, 8, 8, 6, 56⟩,
  ⟨111, 9, 8, 8, 90⟩,
  ⟨111, 10, 8, 8, 90⟩,
  ⟨111, 32, 8, 6, 56⟩,
  ⟨111, 33, 8, 8, 90⟩,
  ⟨111, 34, 8, 8, 90⟩,
  ⟨111, 36, 8, 8, 90⟩,
  ⟨111, 37, 8, 10, 106⟩,
  ⟨111, 40, 8, 8, 90⟩,
  ⟨111, 41, 8, 10, 108⟩,
  ⟨111, 42, 8, 10, 108⟩,
  ⟨111, 64, 8, 8, 56⟩,
  ⟨111, 66, 8, 10, 88⟩,
  ⟨111, 68, 8, 10, 88⟩,
  ⟨111, 72, 8, 8, 90⟩,
  ⟨111, 74, 8, 10, 106⟩,
  ⟨112, 16, 10, 10, 30⟩,
  ⟨112, 32, 10, 10, 30⟩,
  ⟨112, 64, 10, 10, 30⟩,
  ⟨112, 80, 10, 10, 40⟩,
  ⟨113, 1, 10, 10, 40⟩,
  ⟨113, 16, 10, 10, 40⟩,
  ⟨113, 17, 10, 10, 60⟩,
  ⟨113, 32, 10, 10, 40⟩,
  ⟨113, 33, 10, 10, 60⟩,
  ⟨113, 64, 10, 10, 40⟩,
  ⟨113, 80, 10, 10, 60⟩,
  ⟨114, 2, 10, 8, 40⟩,
  ⟨114, 16, 10, 10, 40⟩,
  ⟨114, 18, 10, 10, 60⟩,
  ⟨114, 32, 10, 10, 40⟩,
  ⟨114, 34, 10, 10, 60⟩,
  ⟨114, 64, 10, 10, 40⟩,
  ⟨114, 66, 10, 10, 60⟩,
  ⟨114, 80, 10, 10, 60⟩,
  ⟨114, 82, 10, 10, 60⟩]

theorem erdos1011PriceS10A5L7Range108Keys : erdos1011PriceS10A5L7Range108Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range108Domain 108 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range108Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range108Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range108 {R J : Nat}
    (hR : 108 ≤ R ∧ R < 115) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range108Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range108Keys erdos1011PriceS10A5L7Range108Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range108
