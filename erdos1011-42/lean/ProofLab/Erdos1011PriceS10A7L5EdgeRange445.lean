import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange445Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange445Table : List Erdos1011PriceWitness := [
  ⟨445, 1, 6, 4, 52⟩,
  ⟨445, 4, 6, 4, 52⟩,
  ⟨445, 5, 6, 6, 84⟩,
  ⟨445, 8, 6, 6, 52⟩,
  ⟨445, 9, 6, 6, 84⟩,
  ⟨445, 16, 6, 6, 52⟩,
  ⟨445, 20, 6, 6, 84⟩,
  ⟨445, 32, 6, 6, 52⟩,
  ⟨445, 33, 6, 6, 84⟩,
  ⟨445, 36, 6, 6, 84⟩,
  ⟨445, 37, 6, 8, 106⟩,
  ⟨445, 40, 6, 8, 84⟩,
  ⟨445, 41, 6, 8, 106⟩,
  ⟨445, 48, 6, 8, 84⟩,
  ⟨445, 52, 6, 8, 106⟩,
  ⟨445, 128, 6, 6, 52⟩,
  ⟨445, 129, 6, 6, 84⟩,
  ⟨445, 132, 6, 6, 84⟩,
  ⟨445, 133, 6, 8, 106⟩,
  ⟨445, 136, 6, 8, 84⟩,
  ⟨445, 137, 6, 8, 106⟩,
  ⟨445, 144, 6, 8, 84⟩,
  ⟨445, 148, 6, 8, 106⟩,
  ⟨445, 160, 6, 8, 84⟩,
  ⟨445, 161, 6, 8, 106⟩,
  ⟨445, 164, 6, 8, 106⟩,
  ⟨445, 165, 5, 10, 120⟩,
  ⟨445, 168, 4, 10, 106⟩,
  ⟨445, 169, 4, 10, 116⟩,
  ⟨445, 176, 4, 10, 106⟩,
  ⟨445, 180, 4, 10, 116⟩,
  ⟨445, 256, 6, 6, 52⟩,
  ⟨445, 257, 6, 6, 84⟩,
  ⟨445, 260, 6, 6, 84⟩,
  ⟨445, 261, 6, 8, 106⟩,
  ⟨445, 264, 6, 8, 84⟩,
  ⟨445, 265, 6, 8, 106⟩,
  ⟨445, 272, 6, 8, 84⟩,
  ⟨445, 276, 6, 8, 106⟩,
  ⟨445, 288, 6, 8, 84⟩,
  ⟨445, 289, 6, 8, 106⟩,
  ⟨445, 292, 6, 8, 106⟩,
  ⟨445, 293, 5, 10, 120⟩,
  ⟨445, 296, 4, 10, 106⟩,
  ⟨445, 297, 4, 10, 116⟩,
  ⟨445, 304, 4, 10, 106⟩,
  ⟨445, 308, 4, 10, 116⟩,
  ⟨445, 384, 6, 8, 84⟩,
  ⟨445, 385, 6, 8, 106⟩,
  ⟨445, 388, 6, 8, 106⟩,
  ⟨445, 389, 5, 10, 120⟩,
  ⟨445, 392, 4, 10, 106⟩,
  ⟨445, 393, 4, 10, 116⟩,
  ⟨445, 400, 4, 10, 106⟩,
  ⟨445, 404, 4, 10, 116⟩,
  ⟨445, 416, 4, 10, 104⟩,
  ⟨445, 417, 4, 10, 114⟩,
  ⟨445, 420, 4, 10, 114⟩,
  ⟨445, 421, 4, 12, 122⟩,
  ⟨445, 424, 4, 12, 112⟩,
  ⟨445, 425, 4, 12, 116⟩,
  ⟨445, 432, 4, 12, 112⟩,
  ⟨445, 436, 4, 12, 116⟩]

theorem erdos1011PriceS10A7L5EdgeRange445Keys : erdos1011PriceS10A7L5EdgeRange445Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange445Domain 445 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange445Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange445Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange445 {R J : Nat}
    (hR : 445 ≤ R ∧ R < 446) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange445Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange445Keys erdos1011PriceS10A7L5EdgeRange445Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange445
