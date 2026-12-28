import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange983J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange983J0Table : List Erdos1011PriceWitness := [
  ⟨983, 1, 4, 4, 44⟩,
  ⟨983, 2, 4, 4, 44⟩,
  ⟨983, 4, 4, 2, 44⟩,
  ⟨983, 5, 4, 4, 70⟩,
  ⟨983, 16, 4, 2, 44⟩,
  ⟨983, 18, 4, 4, 70⟩,
  ⟨983, 20, 4, 4, 70⟩,
  ⟨983, 64, 4, 4, 44⟩,
  ⟨983, 65, 4, 6, 70⟩,
  ⟨983, 66, 4, 6, 70⟩,
  ⟨983, 68, 4, 4, 70⟩,
  ⟨983, 69, 4, 6, 90⟩,
  ⟨983, 80, 4, 4, 70⟩,
  ⟨983, 82, 4, 6, 90⟩,
  ⟨983, 84, 4, 6, 90⟩,
  ⟨983, 128, 4, 4, 44⟩,
  ⟨983, 129, 4, 6, 70⟩,
  ⟨983, 130, 4, 6, 70⟩,
  ⟨983, 132, 4, 4, 70⟩,
  ⟨983, 133, 4, 6, 90⟩,
  ⟨983, 144, 4, 4, 70⟩,
  ⟨983, 146, 4, 6, 90⟩,
  ⟨983, 148, 4, 6, 90⟩,
  ⟨983, 192, 4, 6, 70⟩,
  ⟨983, 193, 4, 8, 92⟩,
  ⟨983, 194, 4, 8, 92⟩,
  ⟨983, 196, 4, 6, 90⟩,
  ⟨983, 197, 4, 8, 106⟩,
  ⟨983, 208, 4, 6, 90⟩,
  ⟨983, 210, 4, 8, 106⟩,
  ⟨983, 212, 4, 8, 106⟩,
  ⟨983, 256, 4, 4, 44⟩,
  ⟨983, 257, 4, 6, 70⟩,
  ⟨983, 258, 4, 6, 70⟩,
  ⟨983, 260, 4, 4, 70⟩,
  ⟨983, 261, 4, 6, 90⟩,
  ⟨983, 272, 4, 4, 70⟩,
  ⟨983, 274, 4, 6, 90⟩,
  ⟨983, 276, 4, 6, 90⟩,
  ⟨983, 320, 4, 6, 70⟩,
  ⟨983, 321, 4, 8, 92⟩,
  ⟨983, 322, 4, 8, 92⟩,
  ⟨983, 324, 4, 6, 90⟩,
  ⟨983, 325, 4, 8, 106⟩,
  ⟨983, 336, 4, 6, 90⟩,
  ⟨983, 338, 4, 8, 106⟩,
  ⟨983, 340, 4, 8, 106⟩,
  ⟨983, 384, 4, 6, 70⟩,
  ⟨983, 385, 4, 8, 92⟩,
  ⟨983, 386, 4, 8, 92⟩,
  ⟨983, 388, 4, 6, 90⟩,
  ⟨983, 389, 4, 8, 106⟩,
  ⟨983, 400, 4, 6, 90⟩,
  ⟨983, 402, 4, 8, 106⟩,
  ⟨983, 404, 4, 8, 106⟩,
  ⟨983, 448, 4, 8, 92⟩,
  ⟨983, 449, 3, 10, 105⟩,
  ⟨983, 450, 3, 10, 105⟩,
  ⟨983, 452, 3, 9, 106⟩,
  ⟨983, 453, 3, 10, 114⟩,
  ⟨983, 464, 3, 9, 106⟩,
  ⟨983, 466, 3, 10, 114⟩,
  ⟨983, 468, 3, 10, 117⟩,
  ⟨983, 512, 4, 4, 44⟩,
  ⟨983, 513, 4, 6, 70⟩,
  ⟨983, 514, 4, 6, 70⟩,
  ⟨983, 516, 4, 4, 70⟩,
  ⟨983, 517, 4, 6, 90⟩,
  ⟨983, 528, 4, 4, 70⟩,
  ⟨983, 530, 4, 6, 90⟩,
  ⟨983, 532, 4, 6, 90⟩,
  ⟨983, 576, 4, 6, 70⟩,
  ⟨983, 577, 4, 8, 92⟩,
  ⟨983, 578, 4, 8, 92⟩,
  ⟨983, 580, 4, 6, 90⟩,
  ⟨983, 581, 4, 8, 106⟩,
  ⟨983, 592, 4, 6, 90⟩,
  ⟨983, 594, 4, 8, 106⟩,
  ⟨983, 596, 4, 8, 106⟩,
  ⟨983, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange983J0Keys : erdos1011PriceS10A7L5EdgeRange983J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange983J0Domain 983 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange983J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange983J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange983J0 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange983J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange983J0Keys erdos1011PriceS10A7L5EdgeRange983J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange983J0
