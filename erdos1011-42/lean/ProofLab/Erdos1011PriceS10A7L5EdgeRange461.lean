import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange461Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange461Table : List Erdos1011PriceWitness := [
  ⟨461, 1, 8, 4, 52⟩,
  ⟨461, 4, 8, 6, 54⟩,
  ⟨461, 5, 8, 6, 86⟩,
  ⟨461, 8, 8, 6, 54⟩,
  ⟨461, 9, 8, 6, 86⟩,
  ⟨461, 64, 8, 8, 54⟩,
  ⟨461, 65, 8, 8, 86⟩,
  ⟨461, 68, 8, 8, 88⟩,
  ⟨461, 69, 8, 8, 106⟩,
  ⟨461, 72, 8, 8, 88⟩,
  ⟨461, 73, 8, 8, 106⟩,
  ⟨461, 128, 8, 8, 54⟩,
  ⟨461, 129, 8, 8, 86⟩,
  ⟨461, 132, 8, 8, 88⟩,
  ⟨461, 133, 8, 8, 106⟩,
  ⟨461, 136, 8, 8, 88⟩,
  ⟨461, 137, 8, 8, 106⟩,
  ⟨461, 192, 6, 10, 86⟩,
  ⟨461, 193, 6, 10, 102⟩,
  ⟨461, 196, 6, 10, 102⟩,
  ⟨461, 197, 6, 10, 108⟩,
  ⟨461, 200, 6, 10, 102⟩,
  ⟨461, 201, 6, 10, 108⟩,
  ⟨461, 256, 8, 8, 54⟩,
  ⟨461, 257, 8, 8, 86⟩,
  ⟨461, 260, 8, 8, 88⟩,
  ⟨461, 261, 8, 8, 106⟩,
  ⟨461, 264, 8, 8, 88⟩,
  ⟨461, 265, 8, 8, 106⟩,
  ⟨461, 320, 6, 10, 86⟩,
  ⟨461, 321, 6, 10, 102⟩,
  ⟨461, 324, 6, 10, 102⟩,
  ⟨461, 325, 6, 10, 108⟩,
  ⟨461, 328, 6, 10, 102⟩,
  ⟨461, 329, 6, 10, 108⟩,
  ⟨461, 384, 6, 10, 86⟩,
  ⟨461, 385, 6, 10, 102⟩,
  ⟨461, 388, 6, 10, 102⟩,
  ⟨461, 389, 6, 10, 108⟩,
  ⟨461, 392, 6, 10, 102⟩,
  ⟨461, 393, 6, 10, 108⟩,
  ⟨461, 448, 4, 12, 96⟩,
  ⟨461, 449, 4, 12, 102⟩,
  ⟨461, 452, 4, 12, 96⟩,
  ⟨461, 453, 4, 12, 96⟩,
  ⟨461, 456, 4, 12, 96⟩,
  ⟨461, 457, 4, 12, 96⟩]

theorem erdos1011PriceS10A7L5EdgeRange461Keys : erdos1011PriceS10A7L5EdgeRange461Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange461Domain 461 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange461Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange461Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange461 {R J : Nat}
    (hR : 461 ≤ R ∧ R < 462) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange461Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange461Keys erdos1011PriceS10A7L5EdgeRange461Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange461
