import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange989J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange989J0Table : List Erdos1011PriceWitness := [
  ⟨989, 1, 4, 2, 44⟩,
  ⟨989, 4, 4, 2, 44⟩,
  ⟨989, 5, 4, 4, 70⟩,
  ⟨989, 8, 4, 4, 44⟩,
  ⟨989, 9, 4, 4, 70⟩,
  ⟨989, 16, 4, 4, 44⟩,
  ⟨989, 20, 4, 4, 70⟩,
  ⟨989, 64, 4, 4, 44⟩,
  ⟨989, 65, 4, 4, 70⟩,
  ⟨989, 68, 4, 4, 70⟩,
  ⟨989, 69, 4, 6, 90⟩,
  ⟨989, 72, 4, 6, 70⟩,
  ⟨989, 73, 4, 6, 90⟩,
  ⟨989, 80, 4, 6, 70⟩,
  ⟨989, 84, 4, 6, 90⟩,
  ⟨989, 128, 4, 4, 44⟩,
  ⟨989, 129, 4, 4, 70⟩,
  ⟨989, 132, 4, 4, 70⟩,
  ⟨989, 133, 4, 6, 90⟩,
  ⟨989, 136, 4, 6, 70⟩,
  ⟨989, 137, 4, 6, 90⟩,
  ⟨989, 144, 4, 6, 70⟩,
  ⟨989, 148, 4, 6, 90⟩,
  ⟨989, 192, 4, 6, 70⟩,
  ⟨989, 193, 4, 6, 90⟩,
  ⟨989, 196, 4, 6, 90⟩,
  ⟨989, 197, 4, 8, 106⟩,
  ⟨989, 200, 4, 8, 92⟩,
  ⟨989, 201, 4, 8, 106⟩,
  ⟨989, 208, 4, 8, 92⟩,
  ⟨989, 212, 4, 8, 106⟩,
  ⟨989, 256, 4, 4, 44⟩,
  ⟨989, 257, 4, 4, 70⟩,
  ⟨989, 260, 4, 4, 70⟩,
  ⟨989, 261, 4, 6, 90⟩,
  ⟨989, 264, 4, 6, 70⟩,
  ⟨989, 265, 4, 6, 90⟩,
  ⟨989, 272, 4, 6, 70⟩,
  ⟨989, 276, 4, 6, 90⟩,
  ⟨989, 320, 4, 6, 70⟩,
  ⟨989, 321, 4, 6, 90⟩,
  ⟨989, 324, 4, 6, 90⟩,
  ⟨989, 325, 4, 8, 106⟩,
  ⟨989, 328, 4, 8, 92⟩,
  ⟨989, 329, 4, 8, 106⟩,
  ⟨989, 336, 4, 8, 92⟩,
  ⟨989, 340, 4, 8, 106⟩,
  ⟨989, 384, 4, 6, 70⟩,
  ⟨989, 385, 4, 6, 90⟩,
  ⟨989, 388, 4, 6, 90⟩,
  ⟨989, 389, 4, 8, 106⟩,
  ⟨989, 392, 4, 8, 92⟩,
  ⟨989, 393, 4, 8, 106⟩,
  ⟨989, 400, 4, 8, 92⟩,
  ⟨989, 404, 4, 8, 106⟩,
  ⟨989, 448, 4, 8, 92⟩,
  ⟨989, 449, 3, 9, 106⟩,
  ⟨989, 452, 3, 9, 106⟩,
  ⟨989, 453, 3, 10, 117⟩,
  ⟨989, 456, 3, 10, 105⟩,
  ⟨989, 457, 3, 10, 114⟩,
  ⟨989, 464, 3, 10, 105⟩,
  ⟨989, 468, 3, 10, 114⟩,
  ⟨989, 512, 4, 4, 44⟩,
  ⟨989, 513, 4, 4, 70⟩,
  ⟨989, 516, 4, 4, 70⟩,
  ⟨989, 517, 4, 6, 90⟩,
  ⟨989, 520, 4, 6, 70⟩,
  ⟨989, 521, 4, 6, 90⟩,
  ⟨989, 528, 4, 6, 70⟩,
  ⟨989, 532, 4, 6, 90⟩,
  ⟨989, 576, 4, 6, 70⟩,
  ⟨989, 577, 4, 6, 90⟩,
  ⟨989, 580, 4, 6, 90⟩,
  ⟨989, 581, 4, 8, 106⟩,
  ⟨989, 584, 4, 8, 92⟩,
  ⟨989, 585, 4, 8, 106⟩,
  ⟨989, 592, 4, 8, 92⟩,
  ⟨989, 596, 4, 8, 106⟩,
  ⟨989, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange989J0Keys : erdos1011PriceS10A7L5EdgeRange989J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange989J0Domain 989 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange989J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange989J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange989J0 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange989J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange989J0Keys erdos1011PriceS10A7L5EdgeRange989J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange989J0
