import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1020J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 516))
def erdos1011PriceS10A7L5EdgeRange1020J0Table : List Erdos1011PriceWitness := [
  ⟨1020, 4, 4, 2, 32⟩,
  ⟨1020, 8, 4, 4, 32⟩,
  ⟨1020, 16, 4, 2, 32⟩,
  ⟨1020, 20, 3, 4, 56⟩,
  ⟨1020, 32, 4, 4, 32⟩,
  ⟨1020, 36, 3, 5, 58⟩,
  ⟨1020, 40, 3, 5, 58⟩,
  ⟨1020, 48, 3, 5, 58⟩,
  ⟨1020, 52, 3, 5, 73⟩,
  ⟨1020, 64, 4, 4, 32⟩,
  ⟨1020, 68, 3, 5, 58⟩,
  ⟨1020, 72, 3, 5, 58⟩,
  ⟨1020, 80, 3, 5, 58⟩,
  ⟨1020, 84, 3, 5, 73⟩,
  ⟨1020, 96, 3, 5, 58⟩,
  ⟨1020, 100, 3, 7, 76⟩,
  ⟨1020, 104, 3, 7, 76⟩,
  ⟨1020, 112, 3, 7, 76⟩,
  ⟨1020, 116, 3, 7, 87⟩,
  ⟨1020, 128, 4, 4, 32⟩,
  ⟨1020, 132, 3, 5, 58⟩,
  ⟨1020, 136, 3, 5, 58⟩,
  ⟨1020, 144, 3, 5, 58⟩,
  ⟨1020, 148, 3, 5, 73⟩,
  ⟨1020, 160, 3, 5, 58⟩,
  ⟨1020, 164, 3, 7, 76⟩,
  ⟨1020, 168, 3, 7, 76⟩,
  ⟨1020, 176, 3, 7, 76⟩,
  ⟨1020, 180, 3, 7, 87⟩,
  ⟨1020, 192, 3, 5, 58⟩,
  ⟨1020, 196, 3, 7, 76⟩,
  ⟨1020, 200, 3, 7, 76⟩,
  ⟨1020, 208, 3, 7, 76⟩,
  ⟨1020, 212, 3, 7, 87⟩,
  ⟨1020, 224, 3, 7, 76⟩,
  ⟨1020, 228, 3, 8, 91⟩,
  ⟨1020, 232, 3, 9, 92⟩,
  ⟨1020, 240, 3, 8, 91⟩,
  ⟨1020, 244, 3, 9, 99⟩,
  ⟨1020, 256, 4, 4, 32⟩,
  ⟨1020, 260, 3, 5, 58⟩,
  ⟨1020, 264, 3, 5, 58⟩,
  ⟨1020, 272, 3, 5, 58⟩,
  ⟨1020, 276, 3, 5, 73⟩,
  ⟨1020, 288, 3, 5, 58⟩,
  ⟨1020, 292, 3, 7, 76⟩,
  ⟨1020, 296, 3, 7, 76⟩,
  ⟨1020, 304, 3, 7, 76⟩,
  ⟨1020, 308, 3, 7, 87⟩,
  ⟨1020, 320, 3, 5, 58⟩,
  ⟨1020, 324, 3, 7, 76⟩,
  ⟨1020, 328, 3, 7, 76⟩,
  ⟨1020, 336, 3, 7, 76⟩,
  ⟨1020, 340, 3, 7, 87⟩,
  ⟨1020, 352, 3, 7, 76⟩,
  ⟨1020, 356, 3, 8, 91⟩,
  ⟨1020, 360, 3, 9, 92⟩,
  ⟨1020, 368, 3, 8, 91⟩,
  ⟨1020, 372, 3, 9, 99⟩,
  ⟨1020, 384, 3, 5, 58⟩,
  ⟨1020, 388, 3, 7, 76⟩,
  ⟨1020, 392, 3, 7, 76⟩,
  ⟨1020, 400, 3, 7, 76⟩,
  ⟨1020, 404, 3, 7, 87⟩,
  ⟨1020, 416, 3, 7, 76⟩,
  ⟨1020, 420, 3, 8, 91⟩,
  ⟨1020, 424, 3, 9, 92⟩,
  ⟨1020, 432, 3, 8, 91⟩,
  ⟨1020, 436, 3, 9, 99⟩,
  ⟨1020, 448, 3, 7, 76⟩,
  ⟨1020, 452, 3, 8, 91⟩,
  ⟨1020, 456, 3, 9, 92⟩,
  ⟨1020, 464, 3, 8, 91⟩,
  ⟨1020, 468, 3, 9, 99⟩,
  ⟨1020, 480, 2, 10, 92⟩,
  ⟨1020, 484, 2, 10, 100⟩,
  ⟨1020, 488, 2, 10, 100⟩,
  ⟨1020, 496, 2, 10, 100⟩,
  ⟨1020, 500, 2, 10, 108⟩,
  ⟨1020, 512, 4, 4, 32⟩]

theorem erdos1011PriceS10A7L5EdgeRange1020J0Keys : erdos1011PriceS10A7L5EdgeRange1020J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1020J0Domain 1020 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1020J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1020J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1020J0 {R J : Nat}
    (hR : 1020 ≤ R ∧ R < 1021) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 516)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1020J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1020J0Keys erdos1011PriceS10A7L5EdgeRange1020J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1020J0
