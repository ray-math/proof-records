import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange572Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange572Table : List Erdos1011PriceWitness := [
  ⟨572, 4, 10, 8, 50⟩,
  ⟨572, 8, 10, 10, 50⟩,
  ⟨572, 16, 10, 8, 50⟩,
  ⟨572, 20, 8, 10, 80⟩,
  ⟨572, 32, 10, 10, 50⟩,
  ⟨572, 36, 8, 10, 80⟩,
  ⟨572, 40, 8, 10, 80⟩,
  ⟨572, 48, 8, 10, 80⟩,
  ⟨572, 52, 8, 10, 92⟩,
  ⟨572, 512, 10, 10, 50⟩,
  ⟨572, 516, 8, 10, 80⟩,
  ⟨572, 520, 8, 10, 80⟩,
  ⟨572, 528, 8, 10, 80⟩,
  ⟨572, 532, 8, 10, 92⟩,
  ⟨572, 544, 8, 10, 80⟩,
  ⟨572, 548, 8, 12, 92⟩,
  ⟨572, 552, 8, 12, 92⟩,
  ⟨572, 560, 8, 12, 92⟩,
  ⟨572, 564, 8, 12, 90⟩,
  ⟨573, 1, 8, 6, 56⟩,
  ⟨573, 4, 8, 6, 56⟩,
  ⟨573, 5, 8, 8, 90⟩,
  ⟨573, 8, 8, 8, 56⟩,
  ⟨573, 9, 8, 8, 90⟩,
  ⟨573, 16, 8, 8, 56⟩,
  ⟨573, 20, 8, 8, 90⟩,
  ⟨573, 32, 8, 8, 56⟩,
  ⟨573, 33, 8, 8, 90⟩,
  ⟨573, 36, 8, 8, 90⟩,
  ⟨573, 37, 8, 10, 110⟩,
  ⟨573, 40, 8, 10, 90⟩,
  ⟨573, 41, 8, 10, 110⟩,
  ⟨573, 48, 8, 10, 90⟩,
  ⟨573, 52, 8, 10, 110⟩,
  ⟨573, 512, 8, 8, 56⟩,
  ⟨573, 513, 8, 8, 90⟩,
  ⟨573, 516, 8, 8, 90⟩,
  ⟨573, 517, 8, 10, 110⟩,
  ⟨573, 520, 8, 10, 90⟩,
  ⟨573, 521, 8, 10, 110⟩,
  ⟨573, 528, 8, 10, 90⟩,
  ⟨573, 532, 8, 10, 110⟩,
  ⟨573, 544, 8, 10, 90⟩,
  ⟨573, 545, 8, 10, 110⟩,
  ⟨573, 548, 8, 10, 110⟩,
  ⟨573, 549, 8, 12, 118⟩,
  ⟨573, 552, 6, 12, 108⟩,
  ⟨573, 553, 6, 12, 114⟩,
  ⟨573, 560, 6, 12, 108⟩,
  ⟨573, 564, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange572Keys : erdos1011PriceS10A7L5EdgeRange572Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange572Domain 572 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange572Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange572Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange572 {R J : Nat}
    (hR : 572 ≤ R ∧ R < 574) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange572Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange572Keys erdos1011PriceS10A7L5EdgeRange572Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange572
