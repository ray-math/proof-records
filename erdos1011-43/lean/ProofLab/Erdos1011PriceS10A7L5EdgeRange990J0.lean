import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange990J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A7L5EdgeRange990J0Table : List Erdos1011PriceWitness := [
  ⟨990, 2, 4, 2, 44⟩,
  ⟨990, 4, 4, 4, 44⟩,
  ⟨990, 8, 4, 4, 44⟩,
  ⟨990, 10, 4, 4, 70⟩,
  ⟨990, 16, 4, 2, 44⟩,
  ⟨990, 18, 4, 4, 70⟩,
  ⟨990, 20, 4, 4, 70⟩,
  ⟨990, 64, 4, 4, 44⟩,
  ⟨990, 66, 4, 4, 70⟩,
  ⟨990, 68, 4, 6, 70⟩,
  ⟨990, 72, 4, 6, 70⟩,
  ⟨990, 74, 4, 6, 90⟩,
  ⟨990, 80, 4, 4, 70⟩,
  ⟨990, 82, 4, 6, 90⟩,
  ⟨990, 84, 4, 6, 90⟩,
  ⟨990, 128, 4, 4, 44⟩,
  ⟨990, 130, 4, 4, 70⟩,
  ⟨990, 132, 4, 6, 70⟩,
  ⟨990, 136, 4, 6, 70⟩,
  ⟨990, 138, 4, 6, 90⟩,
  ⟨990, 144, 4, 4, 70⟩,
  ⟨990, 146, 4, 6, 90⟩,
  ⟨990, 148, 4, 6, 90⟩,
  ⟨990, 192, 4, 6, 70⟩,
  ⟨990, 194, 4, 6, 90⟩,
  ⟨990, 196, 4, 8, 92⟩,
  ⟨990, 200, 4, 8, 92⟩,
  ⟨990, 202, 4, 8, 106⟩,
  ⟨990, 208, 4, 6, 90⟩,
  ⟨990, 210, 4, 8, 106⟩,
  ⟨990, 212, 4, 8, 106⟩,
  ⟨990, 256, 4, 4, 44⟩,
  ⟨990, 258, 4, 4, 70⟩,
  ⟨990, 260, 4, 6, 70⟩,
  ⟨990, 264, 4, 6, 70⟩,
  ⟨990, 266, 4, 6, 90⟩,
  ⟨990, 272, 4, 4, 70⟩,
  ⟨990, 274, 4, 6, 90⟩,
  ⟨990, 276, 4, 6, 90⟩,
  ⟨990, 320, 4, 6, 70⟩,
  ⟨990, 322, 4, 6, 90⟩,
  ⟨990, 324, 4, 8, 92⟩,
  ⟨990, 328, 4, 8, 92⟩,
  ⟨990, 330, 4, 8, 106⟩,
  ⟨990, 336, 4, 6, 90⟩,
  ⟨990, 338, 4, 8, 106⟩,
  ⟨990, 340, 4, 8, 106⟩,
  ⟨990, 384, 4, 6, 70⟩,
  ⟨990, 386, 4, 6, 90⟩,
  ⟨990, 388, 4, 8, 92⟩,
  ⟨990, 392, 4, 8, 92⟩,
  ⟨990, 394, 4, 8, 106⟩,
  ⟨990, 400, 4, 6, 90⟩,
  ⟨990, 402, 4, 8, 106⟩,
  ⟨990, 404, 4, 8, 106⟩,
  ⟨990, 448, 4, 8, 92⟩,
  ⟨990, 450, 3, 9, 106⟩,
  ⟨990, 452, 3, 10, 105⟩,
  ⟨990, 456, 3, 10, 105⟩,
  ⟨990, 458, 3, 10, 114⟩,
  ⟨990, 464, 3, 9, 106⟩,
  ⟨990, 466, 3, 10, 117⟩,
  ⟨990, 468, 3, 10, 114⟩,
  ⟨990, 512, 4, 4, 44⟩,
  ⟨990, 514, 4, 4, 70⟩,
  ⟨990, 516, 4, 6, 70⟩,
  ⟨990, 520, 4, 6, 70⟩,
  ⟨990, 522, 4, 6, 90⟩,
  ⟨990, 528, 4, 4, 70⟩,
  ⟨990, 530, 4, 6, 90⟩,
  ⟨990, 532, 4, 6, 90⟩,
  ⟨990, 576, 4, 6, 70⟩,
  ⟨990, 578, 4, 6, 90⟩,
  ⟨990, 580, 4, 8, 92⟩,
  ⟨990, 584, 4, 8, 92⟩,
  ⟨990, 586, 4, 8, 106⟩,
  ⟨990, 592, 4, 6, 90⟩,
  ⟨990, 594, 4, 8, 106⟩,
  ⟨990, 596, 4, 8, 106⟩,
  ⟨990, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange990J0Keys : erdos1011PriceS10A7L5EdgeRange990J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange990J0Domain 990 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange990J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange990J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange990J0 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange990J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange990J0Keys erdos1011PriceS10A7L5EdgeRange990J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange990J0
