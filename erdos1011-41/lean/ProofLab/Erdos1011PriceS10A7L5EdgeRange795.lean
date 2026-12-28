import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange795Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange795Table : List Erdos1011PriceWitness := [
  ⟨795, 1, 8, 8, 56⟩,
  ⟨795, 2, 8, 6, 56⟩,
  ⟨795, 8, 8, 6, 56⟩,
  ⟨795, 9, 8, 8, 90⟩,
  ⟨795, 10, 8, 8, 90⟩,
  ⟨795, 16, 8, 8, 56⟩,
  ⟨795, 18, 8, 8, 90⟩,
  ⟨795, 256, 8, 8, 56⟩,
  ⟨795, 257, 8, 10, 90⟩,
  ⟨795, 258, 8, 8, 90⟩,
  ⟨795, 264, 8, 8, 90⟩,
  ⟨795, 265, 8, 10, 110⟩,
  ⟨795, 266, 8, 10, 110⟩,
  ⟨795, 272, 8, 10, 90⟩,
  ⟨795, 274, 8, 10, 110⟩,
  ⟨795, 512, 8, 8, 56⟩,
  ⟨795, 513, 8, 10, 90⟩,
  ⟨795, 514, 8, 8, 90⟩,
  ⟨795, 520, 8, 8, 90⟩,
  ⟨795, 521, 8, 10, 110⟩,
  ⟨795, 522, 8, 10, 110⟩,
  ⟨795, 528, 8, 10, 90⟩,
  ⟨795, 530, 8, 10, 110⟩,
  ⟨795, 768, 8, 10, 90⟩,
  ⟨795, 769, 6, 12, 108⟩,
  ⟨795, 770, 8, 10, 110⟩,
  ⟨795, 776, 8, 10, 110⟩,
  ⟨795, 777, 6, 12, 114⟩,
  ⟨795, 778, 8, 12, 118⟩,
  ⟨795, 784, 6, 12, 108⟩,
  ⟨795, 786, 6, 12, 114⟩,
  ⟨796, 4, 10, 8, 50⟩,
  ⟨796, 8, 10, 10, 50⟩,
  ⟨796, 16, 10, 8, 50⟩,
  ⟨796, 20, 8, 10, 80⟩,
  ⟨796, 256, 10, 10, 50⟩,
  ⟨796, 260, 8, 10, 80⟩,
  ⟨796, 264, 8, 10, 80⟩,
  ⟨796, 272, 8, 10, 80⟩,
  ⟨796, 276, 8, 10, 92⟩,
  ⟨796, 512, 10, 10, 50⟩,
  ⟨796, 516, 8, 10, 80⟩,
  ⟨796, 520, 8, 10, 80⟩,
  ⟨796, 528, 8, 10, 80⟩,
  ⟨796, 532, 8, 10, 92⟩,
  ⟨796, 768, 8, 10, 80⟩,
  ⟨796, 772, 8, 12, 92⟩,
  ⟨796, 776, 8, 12, 92⟩,
  ⟨796, 784, 8, 12, 92⟩,
  ⟨796, 788, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange795Keys : erdos1011PriceS10A7L5EdgeRange795Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange795Domain 795 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange795Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange795Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange795 {R J : Nat}
    (hR : 795 ≤ R ∧ R < 797) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange795Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange795Keys erdos1011PriceS10A7L5EdgeRange795Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange795
