import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange382Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange382Table : List Erdos1011PriceWitness := [
  ⟨382, 2, 6, 4, 52⟩,
  ⟨382, 4, 6, 6, 52⟩,
  ⟨382, 8, 6, 6, 52⟩,
  ⟨382, 10, 6, 6, 84⟩,
  ⟨382, 16, 6, 4, 52⟩,
  ⟨382, 18, 6, 6, 84⟩,
  ⟨382, 20, 6, 6, 84⟩,
  ⟨382, 32, 6, 6, 52⟩,
  ⟨382, 34, 6, 6, 84⟩,
  ⟨382, 36, 6, 8, 84⟩,
  ⟨382, 40, 6, 8, 84⟩,
  ⟨382, 42, 6, 8, 106⟩,
  ⟨382, 48, 6, 6, 84⟩,
  ⟨382, 50, 6, 8, 106⟩,
  ⟨382, 52, 6, 8, 106⟩,
  ⟨382, 64, 6, 6, 52⟩,
  ⟨382, 66, 6, 6, 84⟩,
  ⟨382, 68, 6, 8, 84⟩,
  ⟨382, 72, 6, 8, 84⟩,
  ⟨382, 74, 6, 8, 106⟩,
  ⟨382, 80, 6, 6, 84⟩,
  ⟨382, 82, 6, 8, 106⟩,
  ⟨382, 84, 6, 8, 106⟩,
  ⟨382, 96, 6, 8, 84⟩,
  ⟨382, 98, 6, 8, 106⟩,
  ⟨382, 100, 4, 10, 106⟩,
  ⟨382, 104, 4, 10, 106⟩,
  ⟨382, 106, 4, 10, 116⟩,
  ⟨382, 112, 6, 8, 106⟩,
  ⟨382, 114, 5, 10, 120⟩,
  ⟨382, 116, 4, 10, 116⟩,
  ⟨382, 256, 6, 6, 52⟩,
  ⟨382, 258, 6, 6, 84⟩,
  ⟨382, 260, 6, 8, 84⟩,
  ⟨382, 264, 6, 8, 84⟩,
  ⟨382, 266, 6, 8, 106⟩,
  ⟨382, 272, 6, 6, 84⟩,
  ⟨382, 274, 6, 8, 106⟩,
  ⟨382, 276, 6, 8, 106⟩,
  ⟨382, 288, 6, 8, 84⟩,
  ⟨382, 290, 6, 8, 106⟩,
  ⟨382, 292, 4, 10, 106⟩,
  ⟨382, 296, 4, 10, 106⟩,
  ⟨382, 298, 4, 10, 116⟩,
  ⟨382, 304, 6, 8, 106⟩,
  ⟨382, 306, 5, 10, 120⟩,
  ⟨382, 308, 4, 10, 116⟩,
  ⟨382, 320, 6, 8, 84⟩,
  ⟨382, 322, 6, 8, 106⟩,
  ⟨382, 324, 4, 10, 106⟩,
  ⟨382, 328, 4, 10, 106⟩,
  ⟨382, 330, 4, 10, 116⟩,
  ⟨382, 336, 6, 8, 106⟩,
  ⟨382, 338, 5, 10, 120⟩,
  ⟨382, 340, 4, 10, 116⟩,
  ⟨382, 352, 4, 10, 104⟩,
  ⟨382, 354, 4, 10, 114⟩,
  ⟨382, 356, 4, 12, 112⟩,
  ⟨382, 360, 4, 12, 112⟩,
  ⟨382, 362, 4, 12, 116⟩,
  ⟨382, 368, 4, 10, 114⟩,
  ⟨382, 370, 4, 12, 122⟩,
  ⟨382, 372, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange382Keys : erdos1011PriceS10A7L5EdgeRange382Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange382Domain 382 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange382Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange382Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange382 {R J : Nat}
    (hR : 382 ≤ R ∧ R < 383) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange382Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange382Keys erdos1011PriceS10A7L5EdgeRange382Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange382
