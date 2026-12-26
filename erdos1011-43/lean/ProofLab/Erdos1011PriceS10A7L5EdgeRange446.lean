import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange446Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange446Table : List Erdos1011PriceWitness := [
  ⟨446, 2, 6, 4, 52⟩,
  ⟨446, 4, 6, 6, 52⟩,
  ⟨446, 8, 6, 6, 52⟩,
  ⟨446, 10, 6, 6, 84⟩,
  ⟨446, 16, 6, 4, 52⟩,
  ⟨446, 18, 6, 6, 84⟩,
  ⟨446, 20, 6, 6, 84⟩,
  ⟨446, 32, 6, 6, 52⟩,
  ⟨446, 34, 6, 6, 84⟩,
  ⟨446, 36, 6, 8, 84⟩,
  ⟨446, 40, 6, 8, 84⟩,
  ⟨446, 42, 6, 8, 106⟩,
  ⟨446, 48, 6, 6, 84⟩,
  ⟨446, 50, 6, 8, 106⟩,
  ⟨446, 52, 6, 8, 106⟩,
  ⟨446, 128, 6, 6, 52⟩,
  ⟨446, 130, 6, 6, 84⟩,
  ⟨446, 132, 6, 8, 84⟩,
  ⟨446, 136, 6, 8, 84⟩,
  ⟨446, 138, 6, 8, 106⟩,
  ⟨446, 144, 6, 6, 84⟩,
  ⟨446, 146, 6, 8, 106⟩,
  ⟨446, 148, 6, 8, 106⟩,
  ⟨446, 160, 6, 8, 84⟩,
  ⟨446, 162, 6, 8, 106⟩,
  ⟨446, 164, 4, 10, 106⟩,
  ⟨446, 168, 4, 10, 106⟩,
  ⟨446, 170, 4, 10, 116⟩,
  ⟨446, 176, 6, 8, 106⟩,
  ⟨446, 178, 5, 10, 120⟩,
  ⟨446, 180, 4, 10, 116⟩,
  ⟨446, 256, 6, 6, 52⟩,
  ⟨446, 258, 6, 6, 84⟩,
  ⟨446, 260, 6, 8, 84⟩,
  ⟨446, 264, 6, 8, 84⟩,
  ⟨446, 266, 6, 8, 106⟩,
  ⟨446, 272, 6, 6, 84⟩,
  ⟨446, 274, 6, 8, 106⟩,
  ⟨446, 276, 6, 8, 106⟩,
  ⟨446, 288, 6, 8, 84⟩,
  ⟨446, 290, 6, 8, 106⟩,
  ⟨446, 292, 4, 10, 106⟩,
  ⟨446, 296, 4, 10, 106⟩,
  ⟨446, 298, 4, 10, 116⟩,
  ⟨446, 304, 6, 8, 106⟩,
  ⟨446, 306, 5, 10, 120⟩,
  ⟨446, 308, 4, 10, 116⟩,
  ⟨446, 384, 6, 8, 84⟩,
  ⟨446, 386, 6, 8, 106⟩,
  ⟨446, 388, 4, 10, 106⟩,
  ⟨446, 392, 4, 10, 106⟩,
  ⟨446, 394, 4, 10, 116⟩,
  ⟨446, 400, 6, 8, 106⟩,
  ⟨446, 402, 5, 10, 120⟩,
  ⟨446, 404, 4, 10, 116⟩,
  ⟨446, 416, 4, 10, 104⟩,
  ⟨446, 418, 4, 10, 114⟩,
  ⟨446, 420, 4, 12, 112⟩,
  ⟨446, 424, 4, 12, 112⟩,
  ⟨446, 426, 4, 12, 116⟩,
  ⟨446, 432, 4, 10, 114⟩,
  ⟨446, 434, 4, 12, 122⟩,
  ⟨446, 436, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange446Keys : erdos1011PriceS10A7L5EdgeRange446Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange446Domain 446 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange446Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange446Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange446 {R J : Nat}
    (hR : 446 ≤ R ∧ R < 447) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange446Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange446Keys erdos1011PriceS10A7L5EdgeRange446Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange446
