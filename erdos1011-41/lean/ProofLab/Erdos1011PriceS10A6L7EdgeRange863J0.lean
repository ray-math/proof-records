import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange863J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A6L7EdgeRange863J0Table : List Erdos1011PriceWitness := [
  ⟨863, 1, 4, 4, 44⟩,
  ⟨863, 2, 4, 4, 44⟩,
  ⟨863, 4, 4, 4, 44⟩,
  ⟨863, 5, 4, 6, 70⟩,
  ⟨863, 8, 4, 4, 44⟩,
  ⟨863, 9, 4, 6, 70⟩,
  ⟨863, 10, 4, 6, 70⟩,
  ⟨863, 16, 4, 2, 44⟩,
  ⟨863, 17, 4, 4, 70⟩,
  ⟨863, 18, 4, 4, 70⟩,
  ⟨863, 20, 4, 4, 70⟩,
  ⟨863, 21, 4, 6, 90⟩,
  ⟨863, 64, 4, 2, 44⟩,
  ⟨863, 66, 4, 4, 70⟩,
  ⟨863, 68, 4, 4, 70⟩,
  ⟨863, 72, 4, 4, 70⟩,
  ⟨863, 74, 4, 6, 90⟩,
  ⟨863, 80, 4, 4, 70⟩,
  ⟨863, 82, 4, 6, 90⟩,
  ⟨863, 84, 4, 6, 90⟩,
  ⟨863, 256, 4, 4, 44⟩,
  ⟨863, 257, 4, 6, 70⟩,
  ⟨863, 258, 4, 6, 70⟩,
  ⟨863, 260, 4, 6, 70⟩,
  ⟨863, 261, 4, 8, 92⟩,
  ⟨863, 264, 4, 6, 70⟩,
  ⟨863, 265, 4, 8, 92⟩,
  ⟨863, 266, 4, 8, 92⟩,
  ⟨863, 272, 4, 4, 70⟩,
  ⟨863, 273, 4, 6, 90⟩,
  ⟨863, 274, 4, 6, 90⟩,
  ⟨863, 276, 4, 6, 90⟩,
  ⟨863, 277, 4, 8, 106⟩,
  ⟨863, 320, 4, 4, 70⟩,
  ⟨863, 322, 4, 6, 90⟩,
  ⟨863, 324, 4, 6, 90⟩,
  ⟨863, 328, 4, 6, 90⟩,
  ⟨863, 330, 4, 8, 106⟩,
  ⟨863, 336, 4, 6, 90⟩,
  ⟨863, 338, 4, 8, 106⟩,
  ⟨863, 340, 4, 8, 106⟩,
  ⟨863, 512, 4, 4, 44⟩,
  ⟨863, 513, 4, 6, 70⟩,
  ⟨863, 514, 4, 6, 70⟩,
  ⟨863, 516, 4, 6, 70⟩,
  ⟨863, 517, 4, 8, 92⟩,
  ⟨863, 520, 4, 6, 70⟩,
  ⟨863, 521, 4, 8, 92⟩,
  ⟨863, 522, 4, 8, 92⟩,
  ⟨863, 528, 4, 4, 70⟩,
  ⟨863, 529, 4, 6, 90⟩,
  ⟨863, 530, 4, 6, 90⟩,
  ⟨863, 532, 4, 6, 90⟩,
  ⟨863, 533, 4, 8, 106⟩,
  ⟨863, 576, 4, 4, 70⟩,
  ⟨863, 578, 4, 6, 90⟩,
  ⟨863, 580, 4, 6, 90⟩,
  ⟨863, 584, 4, 6, 90⟩,
  ⟨863, 586, 4, 8, 106⟩,
  ⟨863, 592, 4, 6, 90⟩,
  ⟨863, 594, 4, 8, 106⟩,
  ⟨863, 596, 4, 8, 106⟩,
  ⟨863, 768, 4, 6, 70⟩,
  ⟨863, 769, 3, 8, 92⟩,
  ⟨863, 770, 4, 8, 92⟩,
  ⟨863, 772, 4, 8, 92⟩,
  ⟨863, 773, 3, 10, 104⟩,
  ⟨863, 776, 3, 8, 92⟩,
  ⟨863, 777, 3, 10, 102⟩,
  ⟨863, 778, 3, 10, 104⟩,
  ⟨863, 784, 4, 6, 90⟩,
  ⟨863, 785, 3, 9, 104⟩,
  ⟨863, 786, 3, 8, 106⟩,
  ⟨863, 788, 3, 9, 106⟩,
  ⟨863, 789, 3, 10, 112⟩,
  ⟨863, 832, 4, 6, 90⟩,
  ⟨863, 834, 3, 9, 106⟩,
  ⟨863, 836, 3, 8, 106⟩,
  ⟨863, 840, 3, 9, 104⟩,
  ⟨863, 842, 3, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange863J0Keys : erdos1011PriceS10A6L7EdgeRange863J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange863J0Domain 863 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange863J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange863J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange863J0 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 864) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange863J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange863J0Keys erdos1011PriceS10A6L7EdgeRange863J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange863J0
