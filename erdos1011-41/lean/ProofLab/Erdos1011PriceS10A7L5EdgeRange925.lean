import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange925Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange925Table : List Erdos1011PriceWitness := [
  ⟨925, 1, 6, 4, 52⟩,
  ⟨925, 4, 6, 4, 52⟩,
  ⟨925, 5, 6, 6, 84⟩,
  ⟨925, 8, 6, 6, 52⟩,
  ⟨925, 9, 6, 6, 84⟩,
  ⟨925, 16, 6, 6, 52⟩,
  ⟨925, 20, 6, 6, 84⟩,
  ⟨925, 128, 6, 6, 52⟩,
  ⟨925, 129, 6, 6, 84⟩,
  ⟨925, 132, 6, 6, 84⟩,
  ⟨925, 133, 6, 8, 106⟩,
  ⟨925, 136, 6, 8, 84⟩,
  ⟨925, 137, 6, 8, 106⟩,
  ⟨925, 144, 6, 8, 84⟩,
  ⟨925, 148, 6, 8, 106⟩,
  ⟨925, 256, 6, 6, 52⟩,
  ⟨925, 257, 6, 6, 84⟩,
  ⟨925, 260, 6, 6, 84⟩,
  ⟨925, 261, 6, 8, 106⟩,
  ⟨925, 264, 6, 8, 84⟩,
  ⟨925, 265, 6, 8, 106⟩,
  ⟨925, 272, 6, 8, 84⟩,
  ⟨925, 276, 6, 8, 106⟩,
  ⟨925, 384, 6, 8, 84⟩,
  ⟨925, 385, 6, 8, 106⟩,
  ⟨925, 388, 6, 8, 106⟩,
  ⟨925, 389, 5, 10, 120⟩,
  ⟨925, 392, 4, 10, 106⟩,
  ⟨925, 393, 4, 10, 116⟩,
  ⟨925, 400, 4, 10, 106⟩,
  ⟨925, 404, 4, 10, 116⟩,
  ⟨925, 512, 6, 6, 52⟩,
  ⟨925, 513, 6, 6, 84⟩,
  ⟨925, 516, 6, 6, 84⟩,
  ⟨925, 517, 6, 8, 106⟩,
  ⟨925, 520, 6, 8, 84⟩,
  ⟨925, 521, 6, 8, 106⟩,
  ⟨925, 528, 6, 8, 84⟩,
  ⟨925, 532, 6, 8, 106⟩,
  ⟨925, 640, 6, 8, 84⟩,
  ⟨925, 641, 6, 8, 106⟩,
  ⟨925, 644, 6, 8, 106⟩,
  ⟨925, 645, 5, 10, 120⟩,
  ⟨925, 648, 4, 10, 106⟩,
  ⟨925, 649, 4, 10, 116⟩,
  ⟨925, 656, 4, 10, 106⟩,
  ⟨925, 660, 4, 10, 116⟩,
  ⟨925, 768, 6, 8, 84⟩,
  ⟨925, 769, 6, 8, 106⟩,
  ⟨925, 772, 6, 8, 106⟩,
  ⟨925, 773, 5, 10, 120⟩,
  ⟨925, 776, 4, 10, 106⟩,
  ⟨925, 777, 4, 10, 116⟩,
  ⟨925, 784, 4, 10, 106⟩,
  ⟨925, 788, 4, 10, 116⟩,
  ⟨925, 896, 4, 10, 104⟩,
  ⟨925, 897, 4, 10, 114⟩,
  ⟨925, 900, 4, 10, 114⟩,
  ⟨925, 901, 4, 12, 122⟩,
  ⟨925, 904, 4, 12, 112⟩,
  ⟨925, 905, 4, 12, 116⟩,
  ⟨925, 912, 4, 12, 112⟩,
  ⟨925, 916, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange925Keys : erdos1011PriceS10A7L5EdgeRange925Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange925Domain 925 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange925Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange925Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange925 {R J : Nat}
    (hR : 925 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange925Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange925Keys erdos1011PriceS10A7L5EdgeRange925Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange925
