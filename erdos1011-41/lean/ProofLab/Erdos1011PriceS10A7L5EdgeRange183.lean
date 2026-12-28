import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange183Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange183Table : List Erdos1011PriceWitness := [
  ⟨183, 1, 8, 8, 56⟩,
  ⟨183, 2, 8, 8, 56⟩,
  ⟨183, 4, 8, 6, 56⟩,
  ⟨183, 5, 8, 8, 90⟩,
  ⟨183, 16, 8, 6, 56⟩,
  ⟨183, 18, 8, 8, 90⟩,
  ⟨183, 20, 8, 8, 90⟩,
  ⟨183, 32, 8, 8, 56⟩,
  ⟨183, 33, 8, 10, 90⟩,
  ⟨183, 34, 8, 10, 90⟩,
  ⟨183, 36, 8, 8, 90⟩,
  ⟨183, 37, 8, 10, 110⟩,
  ⟨183, 48, 8, 8, 90⟩,
  ⟨183, 50, 8, 10, 110⟩,
  ⟨183, 52, 8, 10, 110⟩,
  ⟨183, 128, 8, 8, 56⟩,
  ⟨183, 129, 8, 10, 90⟩,
  ⟨183, 130, 8, 10, 90⟩,
  ⟨183, 132, 8, 8, 90⟩,
  ⟨183, 133, 8, 10, 110⟩,
  ⟨183, 144, 8, 8, 90⟩,
  ⟨183, 146, 8, 10, 110⟩,
  ⟨183, 148, 8, 10, 110⟩,
  ⟨183, 160, 8, 10, 90⟩,
  ⟨183, 161, 6, 12, 108⟩,
  ⟨183, 162, 6, 12, 108⟩,
  ⟨183, 164, 8, 10, 110⟩,
  ⟨183, 165, 6, 12, 114⟩,
  ⟨183, 176, 8, 10, 110⟩,
  ⟨183, 178, 6, 12, 114⟩,
  ⟨183, 180, 8, 12, 118⟩,
  ⟨184, 8, 10, 10, 44⟩,
  ⟨184, 16, 10, 10, 44⟩,
  ⟨184, 32, 10, 10, 44⟩,
  ⟨184, 40, 10, 12, 66⟩,
  ⟨184, 48, 10, 12, 66⟩,
  ⟨184, 128, 10, 10, 44⟩,
  ⟨184, 136, 10, 12, 66⟩,
  ⟨184, 144, 10, 12, 66⟩,
  ⟨184, 160, 8, 12, 66⟩,
  ⟨184, 168, 8, 12, 70⟩,
  ⟨184, 176, 8, 12, 70⟩,
  ⟨185, 1, 10, 8, 50⟩,
  ⟨185, 8, 10, 8, 50⟩,
  ⟨185, 9, 8, 10, 80⟩,
  ⟨185, 16, 10, 10, 50⟩,
  ⟨185, 32, 10, 10, 50⟩,
  ⟨185, 33, 8, 10, 80⟩,
  ⟨185, 40, 8, 10, 80⟩,
  ⟨185, 41, 8, 10, 92⟩,
  ⟨185, 48, 8, 10, 80⟩,
  ⟨185, 128, 10, 10, 50⟩,
  ⟨185, 129, 8, 10, 80⟩,
  ⟨185, 136, 8, 10, 80⟩,
  ⟨185, 137, 8, 10, 92⟩,
  ⟨185, 144, 8, 10, 80⟩,
  ⟨185, 160, 8, 10, 80⟩,
  ⟨185, 161, 8, 12, 92⟩,
  ⟨185, 168, 8, 12, 92⟩,
  ⟨185, 169, 8, 12, 90⟩,
  ⟨185, 176, 8, 12, 92⟩]

theorem erdos1011PriceS10A7L5EdgeRange183Keys : erdos1011PriceS10A7L5EdgeRange183Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange183Domain 183 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange183Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange183Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange183 {R J : Nat}
    (hR : 183 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange183Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange183Keys erdos1011PriceS10A7L5EdgeRange183Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange183
