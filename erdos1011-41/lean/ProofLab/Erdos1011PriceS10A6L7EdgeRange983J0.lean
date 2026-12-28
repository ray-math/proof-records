import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange983J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L7EdgeRange983J0Table : List Erdos1011PriceWitness := [
  ⟨983, 1, 4, 4, 42⟩,
  ⟨983, 2, 4, 4, 42⟩,
  ⟨983, 4, 4, 2, 42⟩,
  ⟨983, 5, 4, 4, 68⟩,
  ⟨983, 16, 4, 0, 40⟩,
  ⟨983, 17, 4, 4, 66⟩,
  ⟨983, 18, 4, 4, 66⟩,
  ⟨983, 20, 4, 2, 66⟩,
  ⟨983, 21, 4, 4, 86⟩,
  ⟨983, 64, 4, 2, 42⟩,
  ⟨983, 66, 4, 4, 68⟩,
  ⟨983, 68, 4, 4, 66⟩,
  ⟨983, 80, 4, 2, 66⟩,
  ⟨983, 82, 4, 4, 86⟩,
  ⟨983, 84, 4, 4, 84⟩,
  ⟨983, 128, 4, 4, 42⟩,
  ⟨983, 129, 4, 6, 68⟩,
  ⟨983, 130, 4, 6, 68⟩,
  ⟨983, 132, 4, 4, 68⟩,
  ⟨983, 133, 4, 6, 88⟩,
  ⟨983, 144, 4, 4, 66⟩,
  ⟨983, 145, 4, 6, 86⟩,
  ⟨983, 146, 4, 6, 86⟩,
  ⟨983, 148, 4, 4, 86⟩,
  ⟨983, 149, 4, 6, 100⟩,
  ⟨983, 192, 4, 4, 68⟩,
  ⟨983, 194, 4, 6, 88⟩,
  ⟨983, 196, 4, 6, 86⟩,
  ⟨983, 208, 4, 4, 86⟩,
  ⟨983, 210, 4, 6, 100⟩,
  ⟨983, 212, 4, 6, 98⟩,
  ⟨983, 256, 4, 4, 42⟩,
  ⟨983, 257, 4, 6, 68⟩,
  ⟨983, 258, 4, 6, 68⟩,
  ⟨983, 260, 4, 4, 68⟩,
  ⟨983, 261, 4, 6, 88⟩,
  ⟨983, 272, 4, 4, 66⟩,
  ⟨983, 273, 4, 6, 86⟩,
  ⟨983, 274, 4, 6, 86⟩,
  ⟨983, 276, 4, 4, 86⟩,
  ⟨983, 277, 4, 6, 100⟩,
  ⟨983, 320, 4, 4, 68⟩,
  ⟨983, 322, 4, 6, 88⟩,
  ⟨983, 324, 4, 6, 86⟩,
  ⟨983, 336, 4, 4, 86⟩,
  ⟨983, 338, 4, 6, 100⟩,
  ⟨983, 340, 4, 6, 98⟩,
  ⟨983, 384, 4, 6, 68⟩,
  ⟨983, 385, 3, 8, 86⟩,
  ⟨983, 386, 3, 8, 86⟩,
  ⟨983, 388, 3, 7, 88⟩,
  ⟨983, 389, 3, 8, 99⟩,
  ⟨983, 400, 4, 6, 86⟩,
  ⟨983, 401, 3, 8, 97⟩,
  ⟨983, 402, 3, 8, 97⟩,
  ⟨983, 404, 3, 7, 99⟩,
  ⟨983, 405, 3, 9, 106⟩,
  ⟨983, 448, 3, 7, 88⟩,
  ⟨983, 450, 3, 8, 99⟩,
  ⟨983, 452, 3, 7, 99⟩,
  ⟨983, 464, 3, 7, 99⟩,
  ⟨983, 466, 3, 9, 106⟩,
  ⟨983, 468, 3, 8, 107⟩,
  ⟨983, 512, 4, 4, 42⟩,
  ⟨983, 513, 4, 6, 68⟩,
  ⟨983, 514, 4, 6, 68⟩,
  ⟨983, 516, 4, 4, 68⟩,
  ⟨983, 517, 4, 6, 88⟩,
  ⟨983, 528, 4, 4, 66⟩,
  ⟨983, 529, 4, 6, 86⟩,
  ⟨983, 530, 4, 6, 86⟩,
  ⟨983, 532, 4, 4, 86⟩,
  ⟨983, 533, 4, 6, 100⟩,
  ⟨983, 576, 4, 4, 68⟩,
  ⟨983, 578, 4, 6, 88⟩,
  ⟨983, 580, 4, 6, 86⟩,
  ⟨983, 592, 4, 4, 86⟩,
  ⟨983, 594, 4, 6, 100⟩,
  ⟨983, 596, 4, 6, 98⟩,
  ⟨983, 640, 4, 6, 68⟩]

theorem erdos1011PriceS10A6L7EdgeRange983J0Keys : erdos1011PriceS10A6L7EdgeRange983J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange983J0Domain 983 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange983J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange983J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange983J0 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange983J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange983J0Keys erdos1011PriceS10A6L7EdgeRange983J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange983J0
