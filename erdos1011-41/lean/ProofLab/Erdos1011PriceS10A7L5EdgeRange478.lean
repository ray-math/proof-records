import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange478Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange478Table : List Erdos1011PriceWitness := [
  ⟨478, 2, 6, 4, 52⟩,
  ⟨478, 4, 6, 6, 52⟩,
  ⟨478, 8, 6, 6, 52⟩,
  ⟨478, 10, 6, 6, 84⟩,
  ⟨478, 16, 6, 4, 52⟩,
  ⟨478, 18, 6, 6, 84⟩,
  ⟨478, 20, 6, 6, 84⟩,
  ⟨478, 64, 6, 6, 52⟩,
  ⟨478, 66, 6, 6, 84⟩,
  ⟨478, 68, 6, 8, 84⟩,
  ⟨478, 72, 6, 8, 84⟩,
  ⟨478, 74, 6, 8, 106⟩,
  ⟨478, 80, 6, 6, 84⟩,
  ⟨478, 82, 6, 8, 106⟩,
  ⟨478, 84, 6, 8, 106⟩,
  ⟨478, 128, 6, 6, 52⟩,
  ⟨478, 130, 6, 6, 84⟩,
  ⟨478, 132, 6, 8, 84⟩,
  ⟨478, 136, 6, 8, 84⟩,
  ⟨478, 138, 6, 8, 106⟩,
  ⟨478, 144, 6, 6, 84⟩,
  ⟨478, 146, 6, 8, 106⟩,
  ⟨478, 148, 6, 8, 106⟩,
  ⟨478, 192, 6, 8, 84⟩,
  ⟨478, 194, 6, 8, 106⟩,
  ⟨478, 196, 4, 10, 106⟩,
  ⟨478, 200, 4, 10, 106⟩,
  ⟨478, 202, 4, 10, 116⟩,
  ⟨478, 208, 6, 8, 106⟩,
  ⟨478, 210, 5, 10, 120⟩,
  ⟨478, 212, 4, 10, 116⟩,
  ⟨478, 256, 6, 6, 52⟩,
  ⟨478, 258, 6, 6, 84⟩,
  ⟨478, 260, 6, 8, 84⟩,
  ⟨478, 264, 6, 8, 84⟩,
  ⟨478, 266, 6, 8, 106⟩,
  ⟨478, 272, 6, 6, 84⟩,
  ⟨478, 274, 6, 8, 106⟩,
  ⟨478, 276, 6, 8, 106⟩,
  ⟨478, 320, 6, 8, 84⟩,
  ⟨478, 322, 6, 8, 106⟩,
  ⟨478, 324, 4, 10, 106⟩,
  ⟨478, 328, 4, 10, 106⟩,
  ⟨478, 330, 4, 10, 116⟩,
  ⟨478, 336, 6, 8, 106⟩,
  ⟨478, 338, 5, 10, 120⟩,
  ⟨478, 340, 4, 10, 116⟩,
  ⟨478, 384, 6, 8, 84⟩,
  ⟨478, 386, 6, 8, 106⟩,
  ⟨478, 388, 4, 10, 106⟩,
  ⟨478, 392, 4, 10, 106⟩,
  ⟨478, 394, 4, 10, 116⟩,
  ⟨478, 400, 6, 8, 106⟩,
  ⟨478, 402, 5, 10, 120⟩,
  ⟨478, 404, 4, 10, 116⟩,
  ⟨478, 448, 4, 10, 104⟩,
  ⟨478, 450, 4, 10, 114⟩,
  ⟨478, 452, 4, 12, 112⟩,
  ⟨478, 456, 4, 12, 112⟩,
  ⟨478, 458, 4, 12, 116⟩,
  ⟨478, 464, 4, 10, 114⟩,
  ⟨478, 466, 4, 12, 122⟩,
  ⟨478, 468, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange478Keys : erdos1011PriceS10A7L5EdgeRange478Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange478Domain 478 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange478Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange478Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange478 {R J : Nat}
    (hR : 478 ≤ R ∧ R < 479) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange478Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange478Keys erdos1011PriceS10A7L5EdgeRange478Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange478
