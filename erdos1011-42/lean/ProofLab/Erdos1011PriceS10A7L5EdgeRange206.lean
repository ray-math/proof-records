import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange206Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange206Table : List Erdos1011PriceWitness := [
  ⟨206, 2, 10, 8, 50⟩,
  ⟨206, 4, 10, 10, 50⟩,
  ⟨206, 8, 10, 8, 50⟩,
  ⟨206, 10, 8, 10, 80⟩,
  ⟨206, 64, 10, 10, 50⟩,
  ⟨206, 66, 8, 10, 80⟩,
  ⟨206, 68, 8, 10, 80⟩,
  ⟨206, 72, 8, 10, 80⟩,
  ⟨206, 74, 8, 10, 92⟩,
  ⟨206, 128, 10, 10, 50⟩,
  ⟨206, 130, 8, 10, 80⟩,
  ⟨206, 132, 8, 10, 80⟩,
  ⟨206, 136, 8, 10, 80⟩,
  ⟨206, 138, 8, 10, 92⟩,
  ⟨206, 192, 8, 10, 80⟩,
  ⟨206, 194, 8, 12, 92⟩,
  ⟨206, 196, 8, 12, 92⟩,
  ⟨206, 200, 8, 12, 92⟩,
  ⟨206, 202, 8, 12, 90⟩,
  ⟨207, 1, 8, 6, 56⟩,
  ⟨207, 2, 8, 8, 56⟩,
  ⟨207, 4, 8, 8, 56⟩,
  ⟨207, 5, 8, 8, 90⟩,
  ⟨207, 8, 8, 6, 56⟩,
  ⟨207, 9, 8, 8, 90⟩,
  ⟨207, 10, 8, 8, 90⟩,
  ⟨207, 64, 8, 8, 56⟩,
  ⟨207, 65, 8, 8, 90⟩,
  ⟨207, 66, 8, 10, 90⟩,
  ⟨207, 68, 8, 10, 90⟩,
  ⟨207, 69, 8, 10, 110⟩,
  ⟨207, 72, 8, 8, 90⟩,
  ⟨207, 73, 8, 10, 110⟩,
  ⟨207, 74, 8, 10, 110⟩,
  ⟨207, 128, 8, 8, 56⟩,
  ⟨207, 129, 8, 8, 90⟩,
  ⟨207, 130, 8, 10, 90⟩,
  ⟨207, 132, 8, 10, 90⟩,
  ⟨207, 133, 8, 10, 110⟩,
  ⟨207, 136, 8, 8, 90⟩,
  ⟨207, 137, 8, 10, 110⟩,
  ⟨207, 138, 8, 10, 110⟩,
  ⟨207, 192, 8, 10, 90⟩,
  ⟨207, 193, 8, 10, 110⟩,
  ⟨207, 194, 6, 12, 108⟩,
  ⟨207, 196, 6, 12, 108⟩,
  ⟨207, 197, 6, 12, 114⟩,
  ⟨207, 200, 8, 10, 110⟩,
  ⟨207, 201, 8, 12, 118⟩,
  ⟨207, 202, 6, 12, 114⟩,
  ⟨208, 16, 10, 10, 42⟩,
  ⟨208, 64, 10, 12, 38⟩,
  ⟨208, 80, 10, 12, 50⟩,
  ⟨208, 128, 10, 12, 38⟩,
  ⟨208, 144, 10, 12, 50⟩,
  ⟨208, 192, 8, 14, 48⟩,
  ⟨208, 208, 0, 14, 42⟩,
  ⟨209, 1, 10, 10, 44⟩,
  ⟨209, 16, 10, 10, 44⟩,
  ⟨209, 64, 10, 10, 44⟩,
  ⟨209, 65, 10, 12, 66⟩,
  ⟨209, 80, 10, 12, 66⟩,
  ⟨209, 128, 10, 10, 44⟩,
  ⟨209, 129, 10, 12, 66⟩,
  ⟨209, 144, 10, 12, 66⟩,
  ⟨209, 192, 8, 12, 66⟩,
  ⟨209, 193, 8, 12, 70⟩,
  ⟨209, 208, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange206Keys : erdos1011PriceS10A7L5EdgeRange206Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange206Domain 206 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange206Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange206Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange206 {R J : Nat}
    (hR : 206 ≤ R ∧ R < 210) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange206Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange206Keys erdos1011PriceS10A7L5EdgeRange206Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange206
