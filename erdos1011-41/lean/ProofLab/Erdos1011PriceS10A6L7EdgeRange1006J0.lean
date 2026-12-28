import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1006J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 674))
def erdos1011PriceS10A6L7EdgeRange1006J0Table : List Erdos1011PriceWitness := [
  ⟨1006, 2, 4, 2, 40⟩,
  ⟨1006, 4, 4, 4, 40⟩,
  ⟨1006, 8, 4, 2, 40⟩,
  ⟨1006, 10, 4, 4, 64⟩,
  ⟨1006, 32, 4, 2, 40⟩,
  ⟨1006, 34, 4, 4, 64⟩,
  ⟨1006, 36, 4, 4, 66⟩,
  ⟨1006, 40, 4, 4, 66⟩,
  ⟨1006, 42, 4, 4, 84⟩,
  ⟨1006, 64, 4, 2, 40⟩,
  ⟨1006, 66, 4, 4, 66⟩,
  ⟨1006, 68, 4, 4, 66⟩,
  ⟨1006, 72, 4, 4, 64⟩,
  ⟨1006, 74, 4, 4, 84⟩,
  ⟨1006, 128, 4, 4, 40⟩,
  ⟨1006, 130, 4, 4, 66⟩,
  ⟨1006, 132, 4, 6, 66⟩,
  ⟨1006, 136, 4, 4, 66⟩,
  ⟨1006, 138, 4, 6, 84⟩,
  ⟨1006, 160, 4, 4, 66⟩,
  ⟨1006, 162, 4, 6, 84⟩,
  ⟨1006, 164, 3, 7, 83⟩,
  ⟨1006, 168, 4, 6, 86⟩,
  ⟨1006, 170, 4, 6, 98⟩,
  ⟨1006, 192, 4, 4, 66⟩,
  ⟨1006, 194, 4, 6, 86⟩,
  ⟨1006, 196, 3, 7, 83⟩,
  ⟨1006, 200, 4, 6, 84⟩,
  ⟨1006, 202, 4, 6, 98⟩,
  ⟨1006, 256, 4, 4, 40⟩,
  ⟨1006, 258, 4, 4, 66⟩,
  ⟨1006, 260, 4, 6, 66⟩,
  ⟨1006, 264, 4, 4, 66⟩,
  ⟨1006, 266, 4, 6, 84⟩,
  ⟨1006, 288, 4, 4, 66⟩,
  ⟨1006, 290, 4, 6, 84⟩,
  ⟨1006, 292, 3, 7, 83⟩,
  ⟨1006, 296, 4, 6, 86⟩,
  ⟨1006, 298, 4, 6, 98⟩,
  ⟨1006, 320, 4, 4, 66⟩,
  ⟨1006, 322, 4, 6, 86⟩,
  ⟨1006, 324, 3, 7, 83⟩,
  ⟨1006, 328, 4, 6, 84⟩,
  ⟨1006, 330, 4, 6, 98⟩,
  ⟨1006, 384, 4, 6, 66⟩,
  ⟨1006, 386, 3, 7, 83⟩,
  ⟨1006, 388, 3, 8, 81⟩,
  ⟨1006, 392, 3, 7, 83⟩,
  ⟨1006, 394, 3, 7, 94⟩,
  ⟨1006, 416, 3, 7, 83⟩,
  ⟨1006, 418, 3, 7, 94⟩,
  ⟨1006, 420, 3, 8, 94⟩,
  ⟨1006, 424, 3, 8, 97⟩,
  ⟨1006, 426, 3, 8, 104⟩,
  ⟨1006, 448, 3, 7, 83⟩,
  ⟨1006, 450, 3, 8, 97⟩,
  ⟨1006, 452, 3, 8, 94⟩,
  ⟨1006, 456, 3, 7, 94⟩,
  ⟨1006, 458, 3, 8, 104⟩,
  ⟨1006, 512, 4, 4, 40⟩,
  ⟨1006, 514, 4, 4, 66⟩,
  ⟨1006, 516, 4, 6, 66⟩,
  ⟨1006, 520, 4, 4, 66⟩,
  ⟨1006, 522, 4, 6, 84⟩,
  ⟨1006, 544, 4, 4, 66⟩,
  ⟨1006, 546, 4, 6, 84⟩,
  ⟨1006, 548, 3, 7, 83⟩,
  ⟨1006, 552, 4, 6, 86⟩,
  ⟨1006, 554, 4, 6, 98⟩,
  ⟨1006, 576, 4, 4, 66⟩,
  ⟨1006, 578, 4, 6, 86⟩,
  ⟨1006, 580, 3, 7, 83⟩,
  ⟨1006, 584, 4, 6, 84⟩,
  ⟨1006, 586, 4, 6, 98⟩,
  ⟨1006, 640, 4, 6, 66⟩,
  ⟨1006, 642, 3, 7, 83⟩,
  ⟨1006, 644, 3, 8, 81⟩,
  ⟨1006, 648, 3, 7, 83⟩,
  ⟨1006, 650, 3, 7, 94⟩,
  ⟨1006, 672, 3, 7, 83⟩]

theorem erdos1011PriceS10A6L7EdgeRange1006J0Keys : erdos1011PriceS10A6L7EdgeRange1006J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1006J0Domain 1006 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1006J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1006J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1006J0 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 674)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1006J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1006J0Keys erdos1011PriceS10A6L7EdgeRange1006J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1006J0
