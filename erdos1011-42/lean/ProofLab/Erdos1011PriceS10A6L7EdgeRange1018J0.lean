import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1018J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A6L7EdgeRange1018J0Table : List Erdos1011PriceWitness := [
  ⟨1018, 2, 4, 0, 40⟩,
  ⟨1018, 8, 4, 2, 42⟩,
  ⟨1018, 10, 4, 2, 66⟩,
  ⟨1018, 16, 4, 4, 42⟩,
  ⟨1018, 18, 4, 4, 66⟩,
  ⟨1018, 32, 4, 4, 42⟩,
  ⟨1018, 34, 4, 4, 66⟩,
  ⟨1018, 40, 4, 4, 68⟩,
  ⟨1018, 42, 4, 4, 86⟩,
  ⟨1018, 64, 4, 2, 42⟩,
  ⟨1018, 66, 4, 2, 66⟩,
  ⟨1018, 72, 4, 4, 66⟩,
  ⟨1018, 74, 4, 4, 84⟩,
  ⟨1018, 80, 4, 4, 68⟩,
  ⟨1018, 82, 4, 4, 86⟩,
  ⟨1018, 128, 4, 4, 42⟩,
  ⟨1018, 130, 4, 4, 66⟩,
  ⟨1018, 136, 4, 4, 68⟩,
  ⟨1018, 138, 4, 4, 86⟩,
  ⟨1018, 144, 4, 6, 68⟩,
  ⟨1018, 146, 4, 6, 86⟩,
  ⟨1018, 160, 4, 6, 68⟩,
  ⟨1018, 162, 4, 6, 86⟩,
  ⟨1018, 168, 4, 6, 88⟩,
  ⟨1018, 170, 4, 6, 100⟩,
  ⟨1018, 192, 4, 4, 68⟩,
  ⟨1018, 194, 4, 4, 86⟩,
  ⟨1018, 200, 4, 6, 86⟩,
  ⟨1018, 202, 4, 6, 98⟩,
  ⟨1018, 208, 4, 6, 88⟩,
  ⟨1018, 210, 4, 6, 100⟩,
  ⟨1018, 256, 4, 4, 42⟩,
  ⟨1018, 258, 4, 4, 66⟩,
  ⟨1018, 264, 4, 4, 68⟩,
  ⟨1018, 266, 4, 4, 86⟩,
  ⟨1018, 272, 4, 6, 68⟩,
  ⟨1018, 274, 4, 6, 86⟩,
  ⟨1018, 288, 4, 6, 68⟩,
  ⟨1018, 290, 4, 6, 86⟩,
  ⟨1018, 296, 4, 6, 88⟩,
  ⟨1018, 298, 4, 6, 100⟩,
  ⟨1018, 320, 4, 4, 68⟩,
  ⟨1018, 322, 4, 4, 86⟩,
  ⟨1018, 328, 4, 6, 86⟩,
  ⟨1018, 330, 4, 6, 98⟩,
  ⟨1018, 336, 4, 6, 88⟩,
  ⟨1018, 338, 4, 6, 100⟩,
  ⟨1018, 384, 4, 6, 68⟩,
  ⟨1018, 386, 4, 6, 86⟩,
  ⟨1018, 392, 3, 7, 88⟩,
  ⟨1018, 394, 3, 7, 99⟩,
  ⟨1018, 400, 3, 8, 86⟩,
  ⟨1018, 402, 3, 8, 97⟩,
  ⟨1018, 416, 3, 8, 86⟩,
  ⟨1018, 418, 3, 8, 97⟩,
  ⟨1018, 424, 3, 8, 99⟩,
  ⟨1018, 426, 3, 9, 106⟩,
  ⟨1018, 448, 3, 7, 88⟩,
  ⟨1018, 450, 3, 7, 99⟩,
  ⟨1018, 456, 3, 7, 99⟩,
  ⟨1018, 458, 3, 8, 107⟩,
  ⟨1018, 464, 3, 8, 99⟩,
  ⟨1018, 466, 3, 9, 106⟩,
  ⟨1018, 512, 4, 4, 42⟩,
  ⟨1018, 514, 4, 4, 66⟩,
  ⟨1018, 520, 4, 4, 68⟩,
  ⟨1018, 522, 4, 4, 86⟩,
  ⟨1018, 528, 4, 6, 68⟩,
  ⟨1018, 530, 4, 6, 86⟩,
  ⟨1018, 544, 4, 6, 68⟩,
  ⟨1018, 546, 4, 6, 86⟩,
  ⟨1018, 552, 4, 6, 88⟩,
  ⟨1018, 554, 4, 6, 100⟩,
  ⟨1018, 576, 4, 4, 68⟩,
  ⟨1018, 578, 4, 4, 86⟩,
  ⟨1018, 584, 4, 6, 86⟩,
  ⟨1018, 586, 4, 6, 98⟩,
  ⟨1018, 592, 4, 6, 88⟩,
  ⟨1018, 594, 4, 6, 100⟩,
  ⟨1018, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange1018J0Keys : erdos1011PriceS10A6L7EdgeRange1018J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1018J0Domain 1018 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1018J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1018J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1018J0 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1018J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1018J0Keys erdos1011PriceS10A6L7EdgeRange1018J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1018J0
