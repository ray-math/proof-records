import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange439Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 6, 6, 52⟩,
  ⟨439, 2, 6, 6, 52⟩,
  ⟨439, 4, 6, 4, 52⟩,
  ⟨439, 5, 6, 6, 84⟩,
  ⟨439, 16, 6, 4, 52⟩,
  ⟨439, 18, 6, 6, 84⟩,
  ⟨439, 20, 6, 6, 84⟩,
  ⟨439, 32, 6, 6, 52⟩,
  ⟨439, 33, 6, 8, 84⟩,
  ⟨439, 34, 6, 8, 84⟩,
  ⟨439, 36, 6, 6, 84⟩,
  ⟨439, 37, 6, 8, 106⟩,
  ⟨439, 48, 6, 6, 84⟩,
  ⟨439, 50, 6, 8, 106⟩,
  ⟨439, 52, 6, 8, 106⟩,
  ⟨439, 128, 6, 6, 52⟩,
  ⟨439, 129, 6, 8, 84⟩,
  ⟨439, 130, 6, 8, 84⟩,
  ⟨439, 132, 6, 6, 84⟩,
  ⟨439, 133, 6, 8, 106⟩,
  ⟨439, 144, 6, 6, 84⟩,
  ⟨439, 146, 6, 8, 106⟩,
  ⟨439, 148, 6, 8, 106⟩,
  ⟨439, 160, 6, 8, 84⟩,
  ⟨439, 161, 4, 10, 106⟩,
  ⟨439, 162, 4, 10, 106⟩,
  ⟨439, 164, 6, 8, 106⟩,
  ⟨439, 165, 4, 10, 116⟩,
  ⟨439, 176, 6, 8, 106⟩,
  ⟨439, 178, 4, 10, 116⟩,
  ⟨439, 180, 5, 10, 120⟩,
  ⟨439, 256, 6, 6, 52⟩,
  ⟨439, 257, 6, 8, 84⟩,
  ⟨439, 258, 6, 8, 84⟩,
  ⟨439, 260, 6, 6, 84⟩,
  ⟨439, 261, 6, 8, 106⟩,
  ⟨439, 272, 6, 6, 84⟩,
  ⟨439, 274, 6, 8, 106⟩,
  ⟨439, 276, 6, 8, 106⟩,
  ⟨439, 288, 6, 8, 84⟩,
  ⟨439, 289, 4, 10, 106⟩,
  ⟨439, 290, 4, 10, 106⟩,
  ⟨439, 292, 6, 8, 106⟩,
  ⟨439, 293, 4, 10, 116⟩,
  ⟨439, 304, 6, 8, 106⟩,
  ⟨439, 306, 4, 10, 116⟩,
  ⟨439, 308, 5, 10, 120⟩,
  ⟨439, 384, 6, 8, 84⟩,
  ⟨439, 385, 4, 10, 106⟩,
  ⟨439, 386, 4, 10, 106⟩,
  ⟨439, 388, 6, 8, 106⟩,
  ⟨439, 389, 4, 10, 116⟩,
  ⟨439, 400, 6, 8, 106⟩,
  ⟨439, 402, 4, 10, 116⟩,
  ⟨439, 404, 5, 10, 120⟩,
  ⟨439, 416, 4, 10, 104⟩,
  ⟨439, 417, 4, 12, 112⟩,
  ⟨439, 418, 4, 12, 112⟩,
  ⟨439, 420, 4, 10, 114⟩,
  ⟨439, 421, 4, 12, 116⟩,
  ⟨439, 432, 4, 10, 114⟩,
  ⟨439, 434, 4, 12, 116⟩,
  ⟨439, 436, 4, 12, 122⟩]

theorem erdos1011PriceS10A7L5EdgeRange439Keys : erdos1011PriceS10A7L5EdgeRange439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange439Domain 439 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange439Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 440) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange439Keys erdos1011PriceS10A7L5EdgeRange439Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange439
