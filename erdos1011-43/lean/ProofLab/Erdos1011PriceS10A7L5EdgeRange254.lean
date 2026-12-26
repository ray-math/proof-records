import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange254Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange254Table : List Erdos1011PriceWitness := [
  ⟨254, 2, 6, 4, 52⟩,
  ⟨254, 4, 6, 6, 52⟩,
  ⟨254, 8, 6, 6, 52⟩,
  ⟨254, 10, 6, 6, 84⟩,
  ⟨254, 16, 6, 4, 52⟩,
  ⟨254, 18, 6, 6, 84⟩,
  ⟨254, 20, 6, 6, 84⟩,
  ⟨254, 32, 6, 6, 52⟩,
  ⟨254, 34, 6, 6, 84⟩,
  ⟨254, 36, 6, 8, 84⟩,
  ⟨254, 40, 6, 8, 84⟩,
  ⟨254, 42, 6, 8, 106⟩,
  ⟨254, 48, 6, 6, 84⟩,
  ⟨254, 50, 6, 8, 106⟩,
  ⟨254, 52, 6, 8, 106⟩,
  ⟨254, 64, 6, 6, 52⟩,
  ⟨254, 66, 6, 6, 84⟩,
  ⟨254, 68, 6, 8, 84⟩,
  ⟨254, 72, 6, 8, 84⟩,
  ⟨254, 74, 6, 8, 106⟩,
  ⟨254, 80, 6, 6, 84⟩,
  ⟨254, 82, 6, 8, 106⟩,
  ⟨254, 84, 6, 8, 106⟩,
  ⟨254, 96, 6, 8, 84⟩,
  ⟨254, 98, 6, 8, 106⟩,
  ⟨254, 100, 4, 10, 106⟩,
  ⟨254, 104, 4, 10, 106⟩,
  ⟨254, 106, 4, 10, 116⟩,
  ⟨254, 112, 6, 8, 106⟩,
  ⟨254, 114, 5, 10, 120⟩,
  ⟨254, 116, 4, 10, 116⟩,
  ⟨254, 128, 6, 6, 52⟩,
  ⟨254, 130, 6, 6, 84⟩,
  ⟨254, 132, 6, 8, 84⟩,
  ⟨254, 136, 6, 8, 84⟩,
  ⟨254, 138, 6, 8, 106⟩,
  ⟨254, 144, 6, 6, 84⟩,
  ⟨254, 146, 6, 8, 106⟩,
  ⟨254, 148, 6, 8, 106⟩,
  ⟨254, 160, 6, 8, 84⟩,
  ⟨254, 162, 6, 8, 106⟩,
  ⟨254, 164, 4, 10, 106⟩,
  ⟨254, 168, 4, 10, 106⟩,
  ⟨254, 170, 4, 10, 116⟩,
  ⟨254, 176, 6, 8, 106⟩,
  ⟨254, 178, 5, 10, 120⟩,
  ⟨254, 180, 4, 10, 116⟩,
  ⟨254, 192, 6, 8, 84⟩,
  ⟨254, 194, 6, 8, 106⟩,
  ⟨254, 196, 4, 10, 106⟩,
  ⟨254, 200, 4, 10, 106⟩,
  ⟨254, 202, 4, 10, 116⟩,
  ⟨254, 208, 6, 8, 106⟩,
  ⟨254, 210, 5, 10, 120⟩,
  ⟨254, 212, 4, 10, 116⟩,
  ⟨254, 224, 4, 10, 104⟩,
  ⟨254, 226, 4, 10, 114⟩,
  ⟨254, 228, 4, 12, 112⟩,
  ⟨254, 232, 4, 12, 112⟩,
  ⟨254, 234, 4, 12, 116⟩,
  ⟨254, 240, 4, 10, 114⟩,
  ⟨254, 242, 4, 12, 122⟩,
  ⟨254, 244, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange254Keys : erdos1011PriceS10A7L5EdgeRange254Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange254Domain 254 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange254Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange254Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange254 {R J : Nat}
    (hR : 254 ≤ R ∧ R < 255) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange254Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange254Keys erdos1011PriceS10A7L5EdgeRange254Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange254
