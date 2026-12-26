import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range183Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 8, 8, 56⟩,
  ⟨183, 2, 8, 8, 56⟩,
  ⟨183, 4, 8, 6, 56⟩,
  ⟨183, 5, 8, 8, 90⟩,
  ⟨183, 16, 8, 6, 56⟩,
  ⟨183, 18, 8, 8, 90⟩,
  ⟨183, 20, 8, 8, 90⟩,
  ⟨183, 32, 8, 8, 56⟩,
  ⟨183, 33, 8, 10, 88⟩,
  ⟨183, 34, 8, 10, 88⟩,
  ⟨183, 36, 8, 8, 90⟩,
  ⟨183, 37, 8, 10, 106⟩,
  ⟨183, 48, 8, 8, 90⟩,
  ⟨183, 50, 8, 10, 106⟩,
  ⟨183, 52, 8, 10, 108⟩,
  ⟨183, 128, 8, 8, 56⟩,
  ⟨183, 129, 8, 10, 88⟩,
  ⟨183, 130, 8, 10, 88⟩,
  ⟨183, 132, 8, 8, 90⟩,
  ⟨183, 133, 8, 10, 106⟩,
  ⟨183, 144, 8, 8, 90⟩,
  ⟨183, 146, 8, 10, 106⟩,
  ⟨183, 148, 8, 10, 108⟩,
  ⟨183, 160, 8, 10, 88⟩,
  ⟨183, 161, 6, 10, 100⟩,
  ⟨183, 162, 6, 10, 100⟩,
  ⟨183, 164, 8, 10, 106⟩,
  ⟨183, 165, 6, 10, 102⟩,
  ⟨183, 176, 8, 10, 106⟩,
  ⟨183, 178, 6, 10, 102⟩,
  ⟨183, 180, 8, 10, 108⟩,
  ⟨184, 8, 10, 10, 40⟩,
  ⟨184, 16, 10, 10, 40⟩,
  ⟨184, 32, 10, 10, 40⟩,
  ⟨184, 40, 10, 10, 60⟩,
  ⟨184, 48, 10, 10, 60⟩,
  ⟨184, 128, 10, 10, 40⟩,
  ⟨184, 136, 10, 10, 60⟩,
  ⟨184, 144, 10, 10, 60⟩,
  ⟨184, 160, 8, 10, 60⟩,
  ⟨184, 168, 8, 10, 58⟩,
  ⟨184, 176, 8, 10, 58⟩,
  ⟨185, 1, 10, 8, 50⟩,
  ⟨185, 8, 10, 8, 50⟩,
  ⟨185, 9, 8, 10, 80⟩,
  ⟨185, 16, 10, 10, 50⟩,
  ⟨185, 32, 10, 10, 50⟩,
  ⟨185, 33, 8, 10, 78⟩,
  ⟨185, 40, 8, 10, 78⟩,
  ⟨185, 41, 8, 10, 86⟩,
  ⟨185, 48, 8, 10, 76⟩,
  ⟨185, 128, 10, 10, 50⟩,
  ⟨185, 129, 8, 10, 78⟩,
  ⟨185, 136, 8, 10, 78⟩,
  ⟨185, 137, 8, 10, 86⟩,
  ⟨185, 144, 8, 10, 76⟩,
  ⟨185, 160, 8, 10, 76⟩,
  ⟨185, 161, 8, 10, 84⟩,
  ⟨185, 168, 8, 10, 84⟩,
  ⟨185, 169, 8, 10, 76⟩,
  ⟨185, 176, 8, 10, 82⟩]

theorem erdos1011PriceS10A5L5Range183Keys : erdos1011PriceS10A5L5Range183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range183Domain 183 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range183Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range183Keys erdos1011PriceS10A5L5Range183Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range183
