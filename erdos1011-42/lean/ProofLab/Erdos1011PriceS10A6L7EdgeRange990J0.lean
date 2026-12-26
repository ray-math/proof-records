import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange990J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A6L7EdgeRange990J0Table : List Erdos1011PriceWitness := [
  ⟨990, 2, 4, 2, 42⟩,
  ⟨990, 4, 4, 4, 42⟩,
  ⟨990, 8, 4, 4, 42⟩,
  ⟨990, 10, 4, 4, 68⟩,
  ⟨990, 16, 4, 2, 42⟩,
  ⟨990, 18, 4, 4, 66⟩,
  ⟨990, 20, 4, 4, 68⟩,
  ⟨990, 64, 4, 0, 40⟩,
  ⟨990, 66, 4, 2, 66⟩,
  ⟨990, 68, 4, 4, 66⟩,
  ⟨990, 72, 4, 4, 66⟩,
  ⟨990, 74, 4, 4, 86⟩,
  ⟨990, 80, 4, 2, 66⟩,
  ⟨990, 82, 4, 4, 84⟩,
  ⟨990, 84, 4, 4, 86⟩,
  ⟨990, 128, 4, 4, 42⟩,
  ⟨990, 130, 4, 4, 68⟩,
  ⟨990, 132, 4, 6, 68⟩,
  ⟨990, 136, 4, 6, 68⟩,
  ⟨990, 138, 4, 6, 88⟩,
  ⟨990, 144, 4, 4, 68⟩,
  ⟨990, 146, 4, 6, 86⟩,
  ⟨990, 148, 4, 6, 88⟩,
  ⟨990, 192, 4, 4, 66⟩,
  ⟨990, 194, 4, 4, 86⟩,
  ⟨990, 196, 4, 6, 86⟩,
  ⟨990, 200, 4, 6, 86⟩,
  ⟨990, 202, 4, 6, 100⟩,
  ⟨990, 208, 4, 4, 86⟩,
  ⟨990, 210, 4, 6, 98⟩,
  ⟨990, 212, 4, 6, 100⟩,
  ⟨990, 256, 4, 4, 42⟩,
  ⟨990, 258, 4, 4, 68⟩,
  ⟨990, 260, 4, 6, 68⟩,
  ⟨990, 264, 4, 6, 68⟩,
  ⟨990, 266, 4, 6, 88⟩,
  ⟨990, 272, 4, 4, 68⟩,
  ⟨990, 274, 4, 6, 86⟩,
  ⟨990, 276, 4, 6, 88⟩,
  ⟨990, 320, 4, 4, 66⟩,
  ⟨990, 322, 4, 4, 86⟩,
  ⟨990, 324, 4, 6, 86⟩,
  ⟨990, 328, 4, 6, 86⟩,
  ⟨990, 330, 4, 6, 100⟩,
  ⟨990, 336, 4, 4, 86⟩,
  ⟨990, 338, 4, 6, 98⟩,
  ⟨990, 340, 4, 6, 100⟩,
  ⟨990, 384, 4, 6, 68⟩,
  ⟨990, 386, 3, 7, 88⟩,
  ⟨990, 388, 3, 8, 86⟩,
  ⟨990, 392, 3, 8, 86⟩,
  ⟨990, 394, 3, 8, 99⟩,
  ⟨990, 400, 3, 7, 88⟩,
  ⟨990, 402, 3, 7, 99⟩,
  ⟨990, 404, 3, 8, 99⟩,
  ⟨990, 448, 4, 6, 86⟩,
  ⟨990, 450, 3, 7, 99⟩,
  ⟨990, 452, 3, 8, 97⟩,
  ⟨990, 456, 3, 8, 97⟩,
  ⟨990, 458, 3, 9, 106⟩,
  ⟨990, 464, 3, 7, 99⟩,
  ⟨990, 466, 3, 8, 107⟩,
  ⟨990, 468, 3, 9, 106⟩,
  ⟨990, 512, 4, 4, 42⟩,
  ⟨990, 514, 4, 4, 68⟩,
  ⟨990, 516, 4, 6, 68⟩,
  ⟨990, 520, 4, 6, 68⟩,
  ⟨990, 522, 4, 6, 88⟩,
  ⟨990, 528, 4, 4, 68⟩,
  ⟨990, 530, 4, 6, 86⟩,
  ⟨990, 532, 4, 6, 88⟩,
  ⟨990, 576, 4, 4, 66⟩,
  ⟨990, 578, 4, 4, 86⟩,
  ⟨990, 580, 4, 6, 86⟩,
  ⟨990, 584, 4, 6, 86⟩,
  ⟨990, 586, 4, 6, 100⟩,
  ⟨990, 592, 4, 4, 86⟩,
  ⟨990, 594, 4, 6, 98⟩,
  ⟨990, 596, 4, 6, 100⟩,
  ⟨990, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange990J0Keys : erdos1011PriceS10A6L7EdgeRange990J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange990J0Domain 990 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange990J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange990J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange990J0 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange990J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange990J0Keys erdos1011PriceS10A6L7EdgeRange990J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange990J0
