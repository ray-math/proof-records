import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange439Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange439Table : List Erdos1011PriceWitness := [
  ⟨439, 1, 4, 4, 38⟩,
  ⟨439, 2, 4, 4, 38⟩,
  ⟨439, 4, 4, 2, 38⟩,
  ⟨439, 5, 4, 4, 60⟩,
  ⟨439, 16, 4, 2, 38⟩,
  ⟨439, 18, 4, 4, 60⟩,
  ⟨439, 20, 4, 4, 60⟩,
  ⟨439, 32, 4, 4, 38⟩,
  ⟨439, 33, 4, 6, 60⟩,
  ⟨439, 34, 4, 6, 60⟩,
  ⟨439, 36, 4, 4, 60⟩,
  ⟨439, 37, 4, 6, 76⟩,
  ⟨439, 48, 4, 4, 60⟩,
  ⟨439, 50, 4, 6, 76⟩,
  ⟨439, 52, 4, 6, 76⟩,
  ⟨439, 128, 4, 4, 38⟩,
  ⟨439, 129, 4, 6, 60⟩,
  ⟨439, 130, 4, 6, 60⟩,
  ⟨439, 132, 4, 4, 60⟩,
  ⟨439, 133, 4, 6, 76⟩,
  ⟨439, 144, 4, 4, 60⟩,
  ⟨439, 146, 4, 6, 76⟩,
  ⟨439, 148, 4, 6, 76⟩,
  ⟨439, 160, 4, 6, 60⟩,
  ⟨439, 161, 3, 8, 77⟩,
  ⟨439, 162, 3, 8, 77⟩,
  ⟨439, 164, 4, 6, 76⟩,
  ⟨439, 165, 3, 8, 87⟩,
  ⟨439, 176, 4, 6, 76⟩,
  ⟨439, 178, 3, 8, 87⟩,
  ⟨439, 180, 4, 8, 88⟩,
  ⟨439, 256, 4, 4, 38⟩,
  ⟨439, 257, 4, 6, 60⟩,
  ⟨439, 258, 4, 6, 60⟩,
  ⟨439, 260, 4, 4, 60⟩,
  ⟨439, 261, 4, 6, 76⟩,
  ⟨439, 272, 4, 4, 60⟩,
  ⟨439, 274, 4, 6, 76⟩,
  ⟨439, 276, 4, 6, 76⟩,
  ⟨439, 288, 4, 6, 60⟩,
  ⟨439, 289, 3, 8, 77⟩,
  ⟨439, 290, 3, 8, 77⟩,
  ⟨439, 292, 4, 6, 76⟩,
  ⟨439, 293, 3, 8, 87⟩,
  ⟨439, 304, 4, 6, 76⟩,
  ⟨439, 306, 3, 8, 87⟩,
  ⟨439, 308, 4, 8, 88⟩,
  ⟨439, 384, 4, 6, 60⟩,
  ⟨439, 385, 3, 8, 77⟩,
  ⟨439, 386, 3, 8, 77⟩,
  ⟨439, 388, 4, 6, 76⟩,
  ⟨439, 389, 3, 8, 87⟩,
  ⟨439, 400, 4, 6, 76⟩,
  ⟨439, 402, 3, 8, 87⟩,
  ⟨439, 404, 4, 8, 88⟩,
  ⟨439, 416, 3, 8, 76⟩,
  ⟨439, 417, 2, 10, 82⟩,
  ⟨439, 418, 2, 10, 82⟩,
  ⟨439, 420, 2, 10, 84⟩,
  ⟨439, 421, 2, 10, 86⟩,
  ⟨439, 432, 2, 10, 84⟩,
  ⟨439, 434, 2, 10, 86⟩,
  ⟨439, 436, 2, 10, 88⟩]

theorem erdos1011PriceS9A6L5EdgeRange439Keys : erdos1011PriceS9A6L5EdgeRange439Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange439Domain 439 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange439Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange439Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange439 {R J : Nat}
    (hR : 439 ≤ R ∧ R < 440) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange439Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange439Keys erdos1011PriceS9A6L5EdgeRange439Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange439
