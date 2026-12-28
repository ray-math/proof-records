import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange558Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange558Table : List Erdos1011PriceWitness := [
  ⟨558, 2, 10, 8, 50⟩,
  ⟨558, 4, 10, 10, 50⟩,
  ⟨558, 8, 10, 8, 50⟩,
  ⟨558, 10, 8, 10, 80⟩,
  ⟨558, 32, 10, 10, 50⟩,
  ⟨558, 34, 8, 10, 80⟩,
  ⟨558, 36, 8, 10, 80⟩,
  ⟨558, 40, 8, 10, 80⟩,
  ⟨558, 42, 8, 10, 92⟩,
  ⟨558, 512, 10, 10, 50⟩,
  ⟨558, 514, 8, 10, 80⟩,
  ⟨558, 516, 8, 10, 80⟩,
  ⟨558, 520, 8, 10, 80⟩,
  ⟨558, 522, 8, 10, 92⟩,
  ⟨558, 544, 8, 10, 80⟩,
  ⟨558, 546, 8, 12, 92⟩,
  ⟨558, 548, 8, 12, 92⟩,
  ⟨558, 552, 8, 12, 92⟩,
  ⟨558, 554, 8, 12, 90⟩,
  ⟨559, 1, 8, 6, 56⟩,
  ⟨559, 2, 8, 8, 56⟩,
  ⟨559, 4, 8, 8, 56⟩,
  ⟨559, 5, 8, 8, 90⟩,
  ⟨559, 8, 8, 6, 56⟩,
  ⟨559, 9, 8, 8, 90⟩,
  ⟨559, 10, 8, 8, 90⟩,
  ⟨559, 32, 8, 8, 56⟩,
  ⟨559, 33, 8, 8, 90⟩,
  ⟨559, 34, 8, 10, 90⟩,
  ⟨559, 36, 8, 10, 90⟩,
  ⟨559, 37, 8, 10, 110⟩,
  ⟨559, 40, 8, 8, 90⟩,
  ⟨559, 41, 8, 10, 110⟩,
  ⟨559, 42, 8, 10, 110⟩,
  ⟨559, 512, 8, 8, 56⟩,
  ⟨559, 513, 8, 8, 90⟩,
  ⟨559, 514, 8, 10, 90⟩,
  ⟨559, 516, 8, 10, 90⟩,
  ⟨559, 517, 8, 10, 110⟩,
  ⟨559, 520, 8, 8, 90⟩,
  ⟨559, 521, 8, 10, 110⟩,
  ⟨559, 522, 8, 10, 110⟩,
  ⟨559, 544, 8, 10, 90⟩,
  ⟨559, 545, 8, 10, 110⟩,
  ⟨559, 546, 6, 12, 108⟩,
  ⟨559, 548, 6, 12, 108⟩,
  ⟨559, 549, 6, 12, 114⟩,
  ⟨559, 552, 8, 10, 110⟩,
  ⟨559, 553, 8, 12, 118⟩,
  ⟨559, 554, 6, 12, 114⟩,
  ⟨560, 16, 10, 10, 42⟩,
  ⟨560, 32, 10, 12, 38⟩,
  ⟨560, 48, 10, 12, 50⟩,
  ⟨560, 512, 10, 12, 38⟩,
  ⟨560, 528, 10, 12, 50⟩,
  ⟨560, 544, 8, 14, 48⟩,
  ⟨560, 560, 0, 14, 42⟩,
  ⟨561, 1, 10, 10, 44⟩,
  ⟨561, 16, 10, 10, 44⟩,
  ⟨561, 32, 10, 10, 44⟩,
  ⟨561, 33, 10, 12, 66⟩,
  ⟨561, 48, 10, 12, 66⟩,
  ⟨561, 512, 10, 10, 44⟩,
  ⟨561, 513, 10, 12, 66⟩,
  ⟨561, 528, 10, 12, 66⟩,
  ⟨561, 544, 8, 12, 66⟩,
  ⟨561, 545, 8, 12, 70⟩,
  ⟨561, 560, 8, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange558Keys : erdos1011PriceS10A7L5EdgeRange558Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange558Domain 558 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange558Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange558Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange558 {R J : Nat}
    (hR : 558 ≤ R ∧ R < 562) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange558Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange558Keys erdos1011PriceS10A7L5EdgeRange558Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange558
