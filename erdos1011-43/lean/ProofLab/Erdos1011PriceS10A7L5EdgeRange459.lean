import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange459Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 8, 6, 54⟩,
  ⟨459, 2, 8, 6, 54⟩,
  ⟨459, 8, 8, 4, 52⟩,
  ⟨459, 9, 8, 6, 86⟩,
  ⟨459, 10, 8, 6, 86⟩,
  ⟨459, 64, 8, 8, 54⟩,
  ⟨459, 65, 8, 8, 88⟩,
  ⟨459, 66, 8, 8, 88⟩,
  ⟨459, 72, 8, 8, 86⟩,
  ⟨459, 73, 8, 8, 106⟩,
  ⟨459, 74, 8, 8, 106⟩,
  ⟨459, 128, 8, 8, 54⟩,
  ⟨459, 129, 8, 8, 88⟩,
  ⟨459, 130, 8, 8, 88⟩,
  ⟨459, 136, 8, 8, 86⟩,
  ⟨459, 137, 8, 8, 106⟩,
  ⟨459, 138, 8, 8, 106⟩,
  ⟨459, 192, 6, 10, 86⟩,
  ⟨459, 193, 6, 10, 102⟩,
  ⟨459, 194, 6, 10, 102⟩,
  ⟨459, 200, 6, 10, 102⟩,
  ⟨459, 201, 6, 10, 108⟩,
  ⟨459, 202, 6, 10, 108⟩,
  ⟨459, 256, 8, 8, 54⟩,
  ⟨459, 257, 8, 8, 88⟩,
  ⟨459, 258, 8, 8, 88⟩,
  ⟨459, 264, 8, 8, 86⟩,
  ⟨459, 265, 8, 8, 106⟩,
  ⟨459, 266, 8, 8, 106⟩,
  ⟨459, 320, 6, 10, 86⟩,
  ⟨459, 321, 6, 10, 102⟩,
  ⟨459, 322, 6, 10, 102⟩,
  ⟨459, 328, 6, 10, 102⟩,
  ⟨459, 329, 6, 10, 108⟩,
  ⟨459, 330, 6, 10, 108⟩,
  ⟨459, 384, 6, 10, 86⟩,
  ⟨459, 385, 6, 10, 102⟩,
  ⟨459, 386, 6, 10, 102⟩,
  ⟨459, 392, 6, 10, 102⟩,
  ⟨459, 393, 6, 10, 108⟩,
  ⟨459, 394, 6, 10, 108⟩,
  ⟨459, 448, 4, 12, 96⟩,
  ⟨459, 449, 4, 12, 96⟩,
  ⟨459, 450, 4, 12, 96⟩,
  ⟨459, 456, 4, 12, 102⟩,
  ⟨459, 457, 4, 12, 96⟩,
  ⟨459, 458, 4, 12, 96⟩,
  ⟨460, 4, 8, 8, 46⟩,
  ⟨460, 8, 8, 8, 46⟩,
  ⟨460, 64, 8, 8, 46⟩,
  ⟨460, 68, 8, 10, 72⟩,
  ⟨460, 72, 8, 10, 72⟩,
  ⟨460, 128, 8, 8, 46⟩,
  ⟨460, 132, 8, 10, 72⟩,
  ⟨460, 136, 8, 10, 72⟩,
  ⟨460, 192, 8, 10, 72⟩,
  ⟨460, 196, 8, 10, 86⟩,
  ⟨460, 200, 8, 10, 86⟩,
  ⟨460, 256, 8, 8, 46⟩,
  ⟨460, 260, 8, 10, 72⟩,
  ⟨460, 264, 8, 10, 72⟩,
  ⟨460, 320, 8, 10, 72⟩,
  ⟨460, 324, 8, 10, 86⟩,
  ⟨460, 328, 8, 10, 86⟩,
  ⟨460, 384, 8, 10, 72⟩,
  ⟨460, 388, 8, 10, 86⟩,
  ⟨460, 392, 8, 10, 86⟩,
  ⟨460, 448, 6, 12, 82⟩,
  ⟨460, 452, 6, 12, 82⟩,
  ⟨460, 456, 6, 12, 82⟩]

theorem erdos1011PriceS10A7L5EdgeRange459Keys : erdos1011PriceS10A7L5EdgeRange459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange459Domain 459 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange459Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange459Keys erdos1011PriceS10A7L5EdgeRange459Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange459
