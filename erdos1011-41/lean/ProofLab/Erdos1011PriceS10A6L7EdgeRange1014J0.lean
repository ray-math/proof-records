import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1014J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 672))
def erdos1011PriceS10A6L7EdgeRange1014J0Table : List Erdos1011PriceWitness := [
  ⟨1014, 2, 4, 2, 40⟩,
  ⟨1014, 4, 4, 2, 40⟩,
  ⟨1014, 16, 4, 2, 40⟩,
  ⟨1014, 18, 4, 4, 64⟩,
  ⟨1014, 20, 4, 4, 66⟩,
  ⟨1014, 32, 4, 4, 40⟩,
  ⟨1014, 34, 4, 4, 66⟩,
  ⟨1014, 36, 4, 4, 66⟩,
  ⟨1014, 64, 4, 2, 40⟩,
  ⟨1014, 66, 4, 4, 66⟩,
  ⟨1014, 68, 4, 4, 64⟩,
  ⟨1014, 80, 4, 4, 64⟩,
  ⟨1014, 82, 4, 4, 84⟩,
  ⟨1014, 84, 4, 4, 84⟩,
  ⟨1014, 128, 4, 4, 40⟩,
  ⟨1014, 130, 4, 4, 66⟩,
  ⟨1014, 132, 4, 4, 66⟩,
  ⟨1014, 144, 4, 4, 66⟩,
  ⟨1014, 146, 4, 6, 84⟩,
  ⟨1014, 148, 4, 6, 86⟩,
  ⟨1014, 160, 4, 6, 66⟩,
  ⟨1014, 162, 3, 7, 83⟩,
  ⟨1014, 164, 3, 7, 83⟩,
  ⟨1014, 192, 4, 4, 66⟩,
  ⟨1014, 194, 4, 6, 86⟩,
  ⟨1014, 196, 4, 6, 84⟩,
  ⟨1014, 208, 4, 6, 84⟩,
  ⟨1014, 210, 4, 6, 98⟩,
  ⟨1014, 212, 4, 6, 98⟩,
  ⟨1014, 256, 4, 4, 40⟩,
  ⟨1014, 258, 4, 4, 66⟩,
  ⟨1014, 260, 4, 4, 66⟩,
  ⟨1014, 272, 4, 4, 66⟩,
  ⟨1014, 274, 4, 6, 84⟩,
  ⟨1014, 276, 4, 6, 86⟩,
  ⟨1014, 288, 4, 6, 66⟩,
  ⟨1014, 290, 3, 7, 83⟩,
  ⟨1014, 292, 3, 7, 83⟩,
  ⟨1014, 320, 4, 4, 66⟩,
  ⟨1014, 322, 4, 6, 86⟩,
  ⟨1014, 324, 4, 6, 84⟩,
  ⟨1014, 336, 4, 6, 84⟩,
  ⟨1014, 338, 4, 6, 98⟩,
  ⟨1014, 340, 4, 6, 98⟩,
  ⟨1014, 384, 4, 6, 66⟩,
  ⟨1014, 386, 3, 7, 83⟩,
  ⟨1014, 388, 3, 7, 83⟩,
  ⟨1014, 400, 3, 7, 83⟩,
  ⟨1014, 402, 3, 7, 94⟩,
  ⟨1014, 404, 3, 8, 97⟩,
  ⟨1014, 416, 3, 8, 81⟩,
  ⟨1014, 418, 3, 8, 94⟩,
  ⟨1014, 420, 3, 8, 94⟩,
  ⟨1014, 448, 3, 7, 83⟩,
  ⟨1014, 450, 3, 8, 97⟩,
  ⟨1014, 452, 3, 7, 94⟩,
  ⟨1014, 464, 3, 7, 94⟩,
  ⟨1014, 466, 3, 8, 104⟩,
  ⟨1014, 468, 3, 8, 104⟩,
  ⟨1014, 512, 4, 4, 40⟩,
  ⟨1014, 514, 4, 4, 66⟩,
  ⟨1014, 516, 4, 4, 66⟩,
  ⟨1014, 528, 4, 4, 66⟩,
  ⟨1014, 530, 4, 6, 84⟩,
  ⟨1014, 532, 4, 6, 86⟩,
  ⟨1014, 544, 4, 6, 66⟩,
  ⟨1014, 546, 3, 7, 83⟩,
  ⟨1014, 548, 3, 7, 83⟩,
  ⟨1014, 576, 4, 4, 66⟩,
  ⟨1014, 578, 4, 6, 86⟩,
  ⟨1014, 580, 4, 6, 84⟩,
  ⟨1014, 592, 4, 6, 84⟩,
  ⟨1014, 594, 4, 6, 98⟩,
  ⟨1014, 596, 4, 6, 98⟩,
  ⟨1014, 640, 4, 6, 66⟩,
  ⟨1014, 642, 3, 7, 83⟩,
  ⟨1014, 644, 3, 7, 83⟩,
  ⟨1014, 656, 3, 7, 83⟩,
  ⟨1014, 658, 3, 7, 94⟩,
  ⟨1014, 660, 3, 8, 97⟩]

theorem erdos1011PriceS10A6L7EdgeRange1014J0Keys : erdos1011PriceS10A6L7EdgeRange1014J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1014J0Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1014J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1014J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1014J0 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 672)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1014J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1014J0Keys erdos1011PriceS10A6L7EdgeRange1014J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1014J0
