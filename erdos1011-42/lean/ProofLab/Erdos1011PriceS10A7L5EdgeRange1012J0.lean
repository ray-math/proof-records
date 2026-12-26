import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1012J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 644))
def erdos1011PriceS10A7L5EdgeRange1012J0Table : List Erdos1011PriceWitness := [
  ⟨1012, 4, 6, 2, 40⟩,
  ⟨1012, 16, 6, 2, 40⟩,
  ⟨1012, 20, 4, 4, 68⟩,
  ⟨1012, 32, 6, 6, 42⟩,
  ⟨1012, 36, 4, 6, 68⟩,
  ⟨1012, 48, 4, 6, 68⟩,
  ⟨1012, 52, 4, 6, 82⟩,
  ⟨1012, 64, 6, 6, 42⟩,
  ⟨1012, 68, 4, 6, 68⟩,
  ⟨1012, 80, 4, 6, 68⟩,
  ⟨1012, 84, 4, 6, 82⟩,
  ⟨1012, 96, 4, 6, 68⟩,
  ⟨1012, 100, 4, 6, 84⟩,
  ⟨1012, 112, 4, 6, 84⟩,
  ⟨1012, 116, 4, 8, 92⟩,
  ⟨1012, 128, 6, 6, 42⟩,
  ⟨1012, 132, 4, 6, 68⟩,
  ⟨1012, 144, 4, 6, 68⟩,
  ⟨1012, 148, 4, 6, 82⟩,
  ⟨1012, 160, 4, 6, 68⟩,
  ⟨1012, 164, 4, 6, 84⟩,
  ⟨1012, 176, 4, 6, 84⟩,
  ⟨1012, 180, 4, 8, 92⟩,
  ⟨1012, 192, 4, 6, 68⟩,
  ⟨1012, 196, 4, 6, 84⟩,
  ⟨1012, 208, 4, 6, 84⟩,
  ⟨1012, 212, 4, 8, 92⟩,
  ⟨1012, 224, 4, 8, 84⟩,
  ⟨1012, 228, 4, 8, 94⟩,
  ⟨1012, 240, 4, 8, 94⟩,
  ⟨1012, 244, 4, 8, 98⟩,
  ⟨1012, 256, 6, 6, 42⟩,
  ⟨1012, 260, 4, 6, 68⟩,
  ⟨1012, 272, 4, 6, 68⟩,
  ⟨1012, 276, 4, 6, 82⟩,
  ⟨1012, 288, 4, 6, 68⟩,
  ⟨1012, 292, 4, 6, 84⟩,
  ⟨1012, 304, 4, 6, 84⟩,
  ⟨1012, 308, 4, 8, 92⟩,
  ⟨1012, 320, 4, 6, 68⟩,
  ⟨1012, 324, 4, 6, 84⟩,
  ⟨1012, 336, 4, 6, 84⟩,
  ⟨1012, 340, 4, 8, 92⟩,
  ⟨1012, 352, 4, 8, 84⟩,
  ⟨1012, 356, 4, 8, 94⟩,
  ⟨1012, 368, 4, 8, 94⟩,
  ⟨1012, 372, 4, 8, 98⟩,
  ⟨1012, 384, 4, 6, 68⟩,
  ⟨1012, 388, 4, 6, 84⟩,
  ⟨1012, 400, 4, 6, 84⟩,
  ⟨1012, 404, 4, 8, 92⟩,
  ⟨1012, 416, 4, 8, 84⟩,
  ⟨1012, 420, 4, 8, 94⟩,
  ⟨1012, 432, 4, 8, 94⟩,
  ⟨1012, 436, 4, 8, 98⟩,
  ⟨1012, 448, 4, 8, 84⟩,
  ⟨1012, 452, 4, 8, 94⟩,
  ⟨1012, 464, 4, 8, 94⟩,
  ⟨1012, 468, 4, 8, 98⟩,
  ⟨1012, 480, 3, 10, 93⟩,
  ⟨1012, 484, 2, 12, 98⟩,
  ⟨1012, 496, 2, 12, 98⟩,
  ⟨1012, 500, 2, 12, 98⟩,
  ⟨1012, 512, 6, 6, 42⟩,
  ⟨1012, 516, 4, 6, 68⟩,
  ⟨1012, 528, 4, 6, 68⟩,
  ⟨1012, 532, 4, 6, 82⟩,
  ⟨1012, 544, 4, 6, 68⟩,
  ⟨1012, 548, 4, 6, 84⟩,
  ⟨1012, 560, 4, 6, 84⟩,
  ⟨1012, 564, 4, 8, 92⟩,
  ⟨1012, 576, 4, 6, 68⟩,
  ⟨1012, 580, 4, 6, 84⟩,
  ⟨1012, 592, 4, 6, 84⟩,
  ⟨1012, 596, 4, 8, 92⟩,
  ⟨1012, 608, 4, 8, 84⟩,
  ⟨1012, 612, 4, 8, 94⟩,
  ⟨1012, 624, 4, 8, 94⟩,
  ⟨1012, 628, 4, 8, 98⟩,
  ⟨1012, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A7L5EdgeRange1012J0Keys : erdos1011PriceS10A7L5EdgeRange1012J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1012J0Domain 1012 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1012J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1012J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1012J0 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 644)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1012J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1012J0Keys erdos1011PriceS10A7L5EdgeRange1012J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1012J0
