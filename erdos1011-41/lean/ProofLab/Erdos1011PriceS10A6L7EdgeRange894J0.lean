import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange894J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A6L7EdgeRange894J0Table : List Erdos1011PriceWitness := [
  ⟨894, 2, 4, 2, 44⟩,
  ⟨894, 4, 4, 4, 44⟩,
  ⟨894, 8, 4, 4, 44⟩,
  ⟨894, 10, 4, 4, 70⟩,
  ⟨894, 16, 4, 4, 44⟩,
  ⟨894, 18, 4, 4, 70⟩,
  ⟨894, 20, 4, 6, 70⟩,
  ⟨894, 32, 4, 4, 44⟩,
  ⟨894, 34, 4, 4, 70⟩,
  ⟨894, 36, 4, 6, 70⟩,
  ⟨894, 40, 4, 6, 70⟩,
  ⟨894, 42, 4, 6, 90⟩,
  ⟨894, 64, 4, 2, 44⟩,
  ⟨894, 66, 4, 4, 70⟩,
  ⟨894, 68, 4, 4, 70⟩,
  ⟨894, 72, 4, 4, 70⟩,
  ⟨894, 74, 4, 6, 90⟩,
  ⟨894, 80, 4, 4, 70⟩,
  ⟨894, 82, 4, 6, 90⟩,
  ⟨894, 84, 4, 6, 90⟩,
  ⟨894, 256, 4, 4, 44⟩,
  ⟨894, 258, 4, 4, 70⟩,
  ⟨894, 260, 4, 6, 70⟩,
  ⟨894, 264, 4, 6, 70⟩,
  ⟨894, 266, 4, 6, 90⟩,
  ⟨894, 272, 4, 6, 70⟩,
  ⟨894, 274, 4, 6, 90⟩,
  ⟨894, 276, 4, 8, 92⟩,
  ⟨894, 288, 4, 6, 70⟩,
  ⟨894, 290, 4, 6, 90⟩,
  ⟨894, 292, 4, 8, 92⟩,
  ⟨894, 296, 4, 8, 92⟩,
  ⟨894, 298, 4, 8, 106⟩,
  ⟨894, 320, 4, 4, 70⟩,
  ⟨894, 322, 4, 6, 90⟩,
  ⟨894, 324, 4, 6, 90⟩,
  ⟨894, 328, 4, 6, 90⟩,
  ⟨894, 330, 4, 8, 106⟩,
  ⟨894, 336, 4, 6, 90⟩,
  ⟨894, 338, 4, 8, 106⟩,
  ⟨894, 340, 4, 8, 106⟩,
  ⟨894, 512, 4, 4, 44⟩,
  ⟨894, 514, 4, 4, 70⟩,
  ⟨894, 516, 4, 6, 70⟩,
  ⟨894, 520, 4, 6, 70⟩,
  ⟨894, 522, 4, 6, 90⟩,
  ⟨894, 528, 4, 6, 70⟩,
  ⟨894, 530, 4, 6, 90⟩,
  ⟨894, 532, 4, 8, 92⟩,
  ⟨894, 544, 4, 6, 70⟩,
  ⟨894, 546, 4, 6, 90⟩,
  ⟨894, 548, 4, 8, 92⟩,
  ⟨894, 552, 4, 8, 92⟩,
  ⟨894, 554, 4, 8, 106⟩,
  ⟨894, 576, 4, 4, 70⟩,
  ⟨894, 578, 4, 6, 90⟩,
  ⟨894, 580, 4, 6, 90⟩,
  ⟨894, 584, 4, 6, 90⟩,
  ⟨894, 586, 4, 8, 106⟩,
  ⟨894, 592, 4, 6, 90⟩,
  ⟨894, 594, 4, 8, 106⟩,
  ⟨894, 596, 4, 8, 106⟩,
  ⟨894, 768, 4, 6, 70⟩,
  ⟨894, 770, 4, 6, 90⟩,
  ⟨894, 772, 3, 8, 92⟩,
  ⟨894, 776, 4, 8, 92⟩,
  ⟨894, 778, 3, 9, 106⟩,
  ⟨894, 784, 4, 8, 92⟩,
  ⟨894, 786, 3, 8, 106⟩,
  ⟨894, 788, 3, 10, 104⟩,
  ⟨894, 800, 3, 8, 92⟩,
  ⟨894, 802, 3, 9, 104⟩,
  ⟨894, 804, 3, 10, 102⟩,
  ⟨894, 808, 3, 10, 104⟩,
  ⟨894, 810, 3, 10, 112⟩,
  ⟨894, 832, 4, 6, 90⟩,
  ⟨894, 834, 4, 8, 106⟩,
  ⟨894, 836, 3, 9, 104⟩,
  ⟨894, 840, 3, 8, 106⟩,
  ⟨894, 842, 3, 10, 116⟩]

theorem erdos1011PriceS10A6L7EdgeRange894J0Keys : erdos1011PriceS10A6L7EdgeRange894J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange894J0Domain 894 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange894J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange894J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange894J0 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange894J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange894J0Keys erdos1011PriceS10A6L7EdgeRange894J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange894J0
