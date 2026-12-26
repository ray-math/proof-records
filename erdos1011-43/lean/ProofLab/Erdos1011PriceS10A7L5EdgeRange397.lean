import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange397Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 10, 6, 52⟩,
  ⟨397, 4, 10, 8, 54⟩,
  ⟨397, 5, 10, 8, 84⟩,
  ⟨397, 8, 10, 8, 54⟩,
  ⟨397, 9, 10, 8, 84⟩,
  ⟨397, 128, 10, 10, 54⟩,
  ⟨397, 129, 10, 10, 84⟩,
  ⟨397, 132, 10, 10, 86⟩,
  ⟨397, 133, 10, 10, 98⟩,
  ⟨397, 136, 10, 10, 86⟩,
  ⟨397, 137, 10, 10, 98⟩,
  ⟨397, 256, 10, 10, 54⟩,
  ⟨397, 257, 10, 10, 84⟩,
  ⟨397, 260, 10, 10, 86⟩,
  ⟨397, 261, 10, 10, 98⟩,
  ⟨397, 264, 10, 10, 86⟩,
  ⟨397, 265, 10, 10, 98⟩,
  ⟨397, 384, 8, 12, 78⟩,
  ⟨397, 385, 8, 12, 90⟩,
  ⟨397, 388, 6, 12, 90⟩,
  ⟨397, 389, 8, 12, 88⟩,
  ⟨397, 392, 6, 12, 90⟩,
  ⟨397, 393, 8, 12, 88⟩,
  ⟨398, 2, 10, 8, 50⟩,
  ⟨398, 4, 10, 10, 50⟩,
  ⟨398, 8, 10, 8, 50⟩,
  ⟨398, 10, 8, 10, 80⟩,
  ⟨398, 128, 10, 10, 50⟩,
  ⟨398, 130, 8, 10, 80⟩,
  ⟨398, 132, 8, 10, 80⟩,
  ⟨398, 136, 8, 10, 80⟩,
  ⟨398, 138, 8, 10, 92⟩,
  ⟨398, 256, 10, 10, 50⟩,
  ⟨398, 258, 8, 10, 80⟩,
  ⟨398, 260, 8, 10, 80⟩,
  ⟨398, 264, 8, 10, 80⟩,
  ⟨398, 266, 8, 10, 92⟩,
  ⟨398, 384, 8, 10, 80⟩,
  ⟨398, 386, 8, 12, 92⟩,
  ⟨398, 388, 8, 12, 92⟩,
  ⟨398, 392, 8, 12, 92⟩,
  ⟨398, 394, 8, 12, 90⟩,
  ⟨399, 1, 8, 6, 56⟩,
  ⟨399, 2, 8, 8, 56⟩,
  ⟨399, 4, 8, 8, 56⟩,
  ⟨399, 5, 8, 8, 90⟩,
  ⟨399, 8, 8, 6, 56⟩,
  ⟨399, 9, 8, 8, 90⟩,
  ⟨399, 10, 8, 8, 90⟩,
  ⟨399, 128, 8, 8, 56⟩,
  ⟨399, 129, 8, 8, 90⟩,
  ⟨399, 130, 8, 10, 90⟩,
  ⟨399, 132, 8, 10, 90⟩,
  ⟨399, 133, 8, 10, 110⟩,
  ⟨399, 136, 8, 8, 90⟩,
  ⟨399, 137, 8, 10, 110⟩,
  ⟨399, 138, 8, 10, 110⟩,
  ⟨399, 256, 8, 8, 56⟩,
  ⟨399, 257, 8, 8, 90⟩,
  ⟨399, 258, 8, 10, 90⟩,
  ⟨399, 260, 8, 10, 90⟩,
  ⟨399, 261, 8, 10, 110⟩,
  ⟨399, 264, 8, 8, 90⟩,
  ⟨399, 265, 8, 10, 110⟩,
  ⟨399, 266, 8, 10, 110⟩,
  ⟨399, 384, 8, 10, 90⟩,
  ⟨399, 385, 8, 10, 110⟩,
  ⟨399, 386, 6, 12, 108⟩,
  ⟨399, 388, 6, 12, 108⟩,
  ⟨399, 389, 6, 12, 114⟩,
  ⟨399, 392, 8, 10, 110⟩,
  ⟨399, 393, 8, 12, 118⟩,
  ⟨399, 394, 6, 12, 114⟩,
  ⟨400, 16, 10, 10, 42⟩,
  ⟨400, 128, 10, 12, 38⟩,
  ⟨400, 144, 10, 12, 50⟩,
  ⟨400, 256, 10, 12, 38⟩,
  ⟨400, 272, 10, 12, 50⟩,
  ⟨400, 384, 8, 14, 48⟩,
  ⟨400, 400, 0, 14, 42⟩]

theorem erdos1011PriceS10A7L5EdgeRange397Keys : erdos1011PriceS10A7L5EdgeRange397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange397Domain 397 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 401) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange397Keys erdos1011PriceS10A7L5EdgeRange397Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange397
