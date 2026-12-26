import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange413Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange413Table : List Erdos1011PriceWitness := [
  ⟨413, 1, 8, 6, 56⟩,
  ⟨413, 4, 8, 6, 56⟩,
  ⟨413, 5, 8, 8, 90⟩,
  ⟨413, 8, 8, 8, 56⟩,
  ⟨413, 9, 8, 8, 90⟩,
  ⟨413, 16, 8, 8, 56⟩,
  ⟨413, 20, 8, 8, 90⟩,
  ⟨413, 128, 8, 8, 56⟩,
  ⟨413, 129, 8, 8, 90⟩,
  ⟨413, 132, 8, 8, 90⟩,
  ⟨413, 133, 8, 10, 110⟩,
  ⟨413, 136, 8, 10, 90⟩,
  ⟨413, 137, 8, 10, 110⟩,
  ⟨413, 144, 8, 10, 90⟩,
  ⟨413, 148, 8, 10, 110⟩,
  ⟨413, 256, 8, 8, 56⟩,
  ⟨413, 257, 8, 8, 90⟩,
  ⟨413, 260, 8, 8, 90⟩,
  ⟨413, 261, 8, 10, 110⟩,
  ⟨413, 264, 8, 10, 90⟩,
  ⟨413, 265, 8, 10, 110⟩,
  ⟨413, 272, 8, 10, 90⟩,
  ⟨413, 276, 8, 10, 110⟩,
  ⟨413, 384, 8, 10, 90⟩,
  ⟨413, 385, 8, 10, 110⟩,
  ⟨413, 388, 8, 10, 110⟩,
  ⟨413, 389, 8, 12, 118⟩,
  ⟨413, 392, 6, 12, 108⟩,
  ⟨413, 393, 6, 12, 114⟩,
  ⟨413, 400, 6, 12, 108⟩,
  ⟨413, 404, 6, 12, 114⟩,
  ⟨414, 2, 8, 6, 56⟩,
  ⟨414, 4, 8, 8, 56⟩,
  ⟨414, 8, 8, 8, 56⟩,
  ⟨414, 10, 8, 8, 90⟩,
  ⟨414, 16, 8, 6, 56⟩,
  ⟨414, 18, 8, 8, 90⟩,
  ⟨414, 20, 8, 8, 90⟩,
  ⟨414, 128, 8, 8, 56⟩,
  ⟨414, 130, 8, 8, 90⟩,
  ⟨414, 132, 8, 10, 90⟩,
  ⟨414, 136, 8, 10, 90⟩,
  ⟨414, 138, 8, 10, 110⟩,
  ⟨414, 144, 8, 8, 90⟩,
  ⟨414, 146, 8, 10, 110⟩,
  ⟨414, 148, 8, 10, 110⟩,
  ⟨414, 256, 8, 8, 56⟩,
  ⟨414, 258, 8, 8, 90⟩,
  ⟨414, 260, 8, 10, 90⟩,
  ⟨414, 264, 8, 10, 90⟩,
  ⟨414, 266, 8, 10, 110⟩,
  ⟨414, 272, 8, 8, 90⟩,
  ⟨414, 274, 8, 10, 110⟩,
  ⟨414, 276, 8, 10, 110⟩,
  ⟨414, 384, 8, 10, 90⟩,
  ⟨414, 386, 8, 10, 110⟩,
  ⟨414, 388, 6, 12, 108⟩,
  ⟨414, 392, 6, 12, 108⟩,
  ⟨414, 394, 6, 12, 114⟩,
  ⟨414, 400, 8, 10, 110⟩,
  ⟨414, 402, 8, 12, 118⟩,
  ⟨414, 404, 6, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange413Keys : erdos1011PriceS10A7L5EdgeRange413Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange413Domain 413 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange413Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange413Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange413 {R J : Nat}
    (hR : 413 ≤ R ∧ R < 415) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange413Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange413Keys erdos1011PriceS10A7L5EdgeRange413Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange413
