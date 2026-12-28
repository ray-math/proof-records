import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1005J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 672))
def erdos1011PriceS10A6L7EdgeRange1005J0Table : List Erdos1011PriceWitness := [
  ⟨1005, 1, 4, 2, 40⟩,
  ⟨1005, 4, 4, 2, 40⟩,
  ⟨1005, 5, 4, 4, 66⟩,
  ⟨1005, 8, 4, 2, 40⟩,
  ⟨1005, 9, 4, 4, 64⟩,
  ⟨1005, 32, 4, 2, 40⟩,
  ⟨1005, 33, 4, 4, 64⟩,
  ⟨1005, 36, 4, 4, 64⟩,
  ⟨1005, 37, 4, 4, 84⟩,
  ⟨1005, 40, 4, 4, 66⟩,
  ⟨1005, 41, 4, 4, 84⟩,
  ⟨1005, 64, 4, 4, 40⟩,
  ⟨1005, 68, 4, 4, 66⟩,
  ⟨1005, 72, 4, 4, 66⟩,
  ⟨1005, 128, 4, 4, 40⟩,
  ⟨1005, 129, 4, 4, 66⟩,
  ⟨1005, 132, 4, 4, 66⟩,
  ⟨1005, 133, 4, 6, 86⟩,
  ⟨1005, 136, 4, 4, 66⟩,
  ⟨1005, 137, 4, 6, 84⟩,
  ⟨1005, 160, 4, 4, 66⟩,
  ⟨1005, 161, 4, 6, 84⟩,
  ⟨1005, 164, 4, 6, 84⟩,
  ⟨1005, 165, 4, 6, 98⟩,
  ⟨1005, 168, 4, 6, 86⟩,
  ⟨1005, 169, 4, 6, 98⟩,
  ⟨1005, 192, 4, 6, 66⟩,
  ⟨1005, 196, 3, 7, 83⟩,
  ⟨1005, 200, 3, 7, 83⟩,
  ⟨1005, 256, 4, 4, 40⟩,
  ⟨1005, 257, 4, 4, 66⟩,
  ⟨1005, 260, 4, 4, 66⟩,
  ⟨1005, 261, 4, 6, 86⟩,
  ⟨1005, 264, 4, 4, 66⟩,
  ⟨1005, 265, 4, 6, 84⟩,
  ⟨1005, 288, 4, 4, 66⟩,
  ⟨1005, 289, 4, 6, 84⟩,
  ⟨1005, 292, 4, 6, 84⟩,
  ⟨1005, 293, 4, 6, 98⟩,
  ⟨1005, 296, 4, 6, 86⟩,
  ⟨1005, 297, 4, 6, 98⟩,
  ⟨1005, 320, 4, 6, 66⟩,
  ⟨1005, 324, 3, 7, 83⟩,
  ⟨1005, 328, 3, 7, 83⟩,
  ⟨1005, 384, 4, 6, 66⟩,
  ⟨1005, 385, 3, 7, 83⟩,
  ⟨1005, 388, 3, 7, 83⟩,
  ⟨1005, 389, 3, 8, 97⟩,
  ⟨1005, 392, 3, 7, 83⟩,
  ⟨1005, 393, 3, 7, 94⟩,
  ⟨1005, 416, 3, 7, 83⟩,
  ⟨1005, 417, 3, 7, 94⟩,
  ⟨1005, 420, 3, 7, 94⟩,
  ⟨1005, 421, 3, 8, 104⟩,
  ⟨1005, 424, 3, 8, 97⟩,
  ⟨1005, 425, 3, 8, 104⟩,
  ⟨1005, 448, 3, 8, 81⟩,
  ⟨1005, 452, 3, 8, 94⟩,
  ⟨1005, 456, 3, 8, 94⟩,
  ⟨1005, 512, 4, 4, 40⟩,
  ⟨1005, 513, 4, 4, 66⟩,
  ⟨1005, 516, 4, 4, 66⟩,
  ⟨1005, 517, 4, 6, 86⟩,
  ⟨1005, 520, 4, 4, 66⟩,
  ⟨1005, 521, 4, 6, 84⟩,
  ⟨1005, 544, 4, 4, 66⟩,
  ⟨1005, 545, 4, 6, 84⟩,
  ⟨1005, 548, 4, 6, 84⟩,
  ⟨1005, 549, 4, 6, 98⟩,
  ⟨1005, 552, 4, 6, 86⟩,
  ⟨1005, 553, 4, 6, 98⟩,
  ⟨1005, 576, 4, 6, 66⟩,
  ⟨1005, 580, 3, 7, 83⟩,
  ⟨1005, 584, 3, 7, 83⟩,
  ⟨1005, 640, 4, 6, 66⟩,
  ⟨1005, 641, 3, 7, 83⟩,
  ⟨1005, 644, 3, 7, 83⟩,
  ⟨1005, 645, 3, 8, 97⟩,
  ⟨1005, 648, 3, 7, 83⟩,
  ⟨1005, 649, 3, 7, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1005J0Keys : erdos1011PriceS10A6L7EdgeRange1005J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1005J0Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1005J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1005J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1005J0 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 672)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1005J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1005J0Keys erdos1011PriceS10A6L7EdgeRange1005J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1005J0
