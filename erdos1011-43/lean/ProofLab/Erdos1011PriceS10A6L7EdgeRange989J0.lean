import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange989J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 656))
def erdos1011PriceS10A6L7EdgeRange989J0Table : List Erdos1011PriceWitness := [
  ⟨989, 1, 4, 2, 40⟩,
  ⟨989, 4, 4, 2, 40⟩,
  ⟨989, 5, 4, 4, 66⟩,
  ⟨989, 8, 4, 4, 40⟩,
  ⟨989, 9, 4, 4, 66⟩,
  ⟨989, 16, 4, 2, 40⟩,
  ⟨989, 17, 4, 4, 64⟩,
  ⟨989, 20, 4, 4, 64⟩,
  ⟨989, 21, 4, 4, 84⟩,
  ⟨989, 64, 4, 2, 40⟩,
  ⟨989, 68, 4, 4, 64⟩,
  ⟨989, 72, 4, 4, 66⟩,
  ⟨989, 80, 4, 4, 66⟩,
  ⟨989, 84, 4, 4, 84⟩,
  ⟨989, 128, 4, 4, 40⟩,
  ⟨989, 129, 4, 4, 66⟩,
  ⟨989, 132, 4, 4, 66⟩,
  ⟨989, 133, 4, 6, 86⟩,
  ⟨989, 136, 4, 6, 66⟩,
  ⟨989, 137, 3, 7, 83⟩,
  ⟨989, 144, 4, 4, 66⟩,
  ⟨989, 145, 4, 6, 84⟩,
  ⟨989, 148, 4, 6, 84⟩,
  ⟨989, 149, 4, 6, 98⟩,
  ⟨989, 192, 4, 4, 66⟩,
  ⟨989, 196, 4, 6, 84⟩,
  ⟨989, 200, 3, 7, 83⟩,
  ⟨989, 208, 4, 6, 86⟩,
  ⟨989, 212, 4, 6, 98⟩,
  ⟨989, 256, 4, 4, 40⟩,
  ⟨989, 257, 4, 4, 66⟩,
  ⟨989, 260, 4, 4, 66⟩,
  ⟨989, 261, 4, 6, 86⟩,
  ⟨989, 264, 4, 6, 66⟩,
  ⟨989, 265, 3, 7, 83⟩,
  ⟨989, 272, 4, 4, 66⟩,
  ⟨989, 273, 4, 6, 84⟩,
  ⟨989, 276, 4, 6, 84⟩,
  ⟨989, 277, 4, 6, 98⟩,
  ⟨989, 320, 4, 4, 66⟩,
  ⟨989, 324, 4, 6, 84⟩,
  ⟨989, 328, 3, 7, 83⟩,
  ⟨989, 336, 4, 6, 86⟩,
  ⟨989, 340, 4, 6, 98⟩,
  ⟨989, 384, 4, 6, 66⟩,
  ⟨989, 385, 3, 7, 83⟩,
  ⟨989, 388, 3, 7, 83⟩,
  ⟨989, 389, 3, 8, 97⟩,
  ⟨989, 392, 3, 8, 81⟩,
  ⟨989, 393, 3, 8, 94⟩,
  ⟨989, 400, 3, 7, 83⟩,
  ⟨989, 401, 3, 7, 94⟩,
  ⟨989, 404, 3, 7, 94⟩,
  ⟨989, 405, 3, 8, 104⟩,
  ⟨989, 448, 3, 7, 83⟩,
  ⟨989, 452, 3, 7, 94⟩,
  ⟨989, 456, 3, 8, 94⟩,
  ⟨989, 464, 3, 8, 97⟩,
  ⟨989, 468, 3, 8, 104⟩,
  ⟨989, 512, 4, 4, 40⟩,
  ⟨989, 513, 4, 4, 66⟩,
  ⟨989, 516, 4, 4, 66⟩,
  ⟨989, 517, 4, 6, 86⟩,
  ⟨989, 520, 4, 6, 66⟩,
  ⟨989, 521, 3, 7, 83⟩,
  ⟨989, 528, 4, 4, 66⟩,
  ⟨989, 529, 4, 6, 84⟩,
  ⟨989, 532, 4, 6, 84⟩,
  ⟨989, 533, 4, 6, 98⟩,
  ⟨989, 576, 4, 4, 66⟩,
  ⟨989, 580, 4, 6, 84⟩,
  ⟨989, 584, 3, 7, 83⟩,
  ⟨989, 592, 4, 6, 86⟩,
  ⟨989, 596, 4, 6, 98⟩,
  ⟨989, 640, 4, 6, 66⟩,
  ⟨989, 641, 3, 7, 83⟩,
  ⟨989, 644, 3, 7, 83⟩,
  ⟨989, 645, 3, 8, 97⟩,
  ⟨989, 648, 3, 8, 81⟩,
  ⟨989, 649, 3, 8, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange989J0Keys : erdos1011PriceS10A6L7EdgeRange989J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange989J0Domain 989 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange989J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange989J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange989J0 {R J : Nat}
    (hR : 989 ≤ R ∧ R < 990) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 656)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange989J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange989J0Keys erdos1011PriceS10A6L7EdgeRange989J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange989J0
