import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange735J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 720))
def erdos1011PriceS10A6L7EdgeRange735J0Table : List Erdos1011PriceWitness := [
  ⟨735, 1, 4, 4, 44⟩,
  ⟨735, 2, 4, 4, 44⟩,
  ⟨735, 4, 4, 4, 44⟩,
  ⟨735, 5, 4, 6, 70⟩,
  ⟨735, 8, 4, 4, 44⟩,
  ⟨735, 9, 4, 6, 70⟩,
  ⟨735, 10, 4, 6, 70⟩,
  ⟨735, 16, 4, 2, 44⟩,
  ⟨735, 17, 4, 4, 70⟩,
  ⟨735, 18, 4, 4, 70⟩,
  ⟨735, 20, 4, 4, 70⟩,
  ⟨735, 21, 4, 6, 90⟩,
  ⟨735, 64, 4, 2, 44⟩,
  ⟨735, 66, 4, 4, 70⟩,
  ⟨735, 68, 4, 4, 70⟩,
  ⟨735, 72, 4, 4, 70⟩,
  ⟨735, 74, 4, 6, 90⟩,
  ⟨735, 80, 4, 4, 70⟩,
  ⟨735, 82, 4, 6, 90⟩,
  ⟨735, 84, 4, 6, 90⟩,
  ⟨735, 128, 4, 4, 44⟩,
  ⟨735, 129, 4, 6, 70⟩,
  ⟨735, 130, 4, 6, 70⟩,
  ⟨735, 132, 4, 6, 70⟩,
  ⟨735, 133, 4, 8, 92⟩,
  ⟨735, 136, 4, 6, 70⟩,
  ⟨735, 137, 4, 8, 92⟩,
  ⟨735, 138, 4, 8, 92⟩,
  ⟨735, 144, 4, 4, 70⟩,
  ⟨735, 145, 4, 6, 90⟩,
  ⟨735, 146, 4, 6, 90⟩,
  ⟨735, 148, 4, 6, 90⟩,
  ⟨735, 149, 4, 8, 106⟩,
  ⟨735, 192, 4, 4, 70⟩,
  ⟨735, 194, 4, 6, 90⟩,
  ⟨735, 196, 4, 6, 90⟩,
  ⟨735, 200, 4, 6, 90⟩,
  ⟨735, 202, 4, 8, 106⟩,
  ⟨735, 208, 4, 6, 90⟩,
  ⟨735, 210, 4, 8, 106⟩,
  ⟨735, 212, 4, 8, 106⟩,
  ⟨735, 512, 4, 4, 44⟩,
  ⟨735, 513, 4, 6, 70⟩,
  ⟨735, 514, 4, 6, 70⟩,
  ⟨735, 516, 4, 6, 70⟩,
  ⟨735, 517, 4, 8, 92⟩,
  ⟨735, 520, 4, 6, 70⟩,
  ⟨735, 521, 4, 8, 92⟩,
  ⟨735, 522, 4, 8, 92⟩,
  ⟨735, 528, 4, 4, 70⟩,
  ⟨735, 529, 4, 6, 90⟩,
  ⟨735, 530, 4, 6, 90⟩,
  ⟨735, 532, 4, 6, 90⟩,
  ⟨735, 533, 4, 8, 106⟩,
  ⟨735, 576, 4, 4, 70⟩,
  ⟨735, 578, 4, 6, 90⟩,
  ⟨735, 580, 4, 6, 90⟩,
  ⟨735, 584, 4, 6, 90⟩,
  ⟨735, 586, 4, 8, 106⟩,
  ⟨735, 592, 4, 6, 90⟩,
  ⟨735, 594, 4, 8, 106⟩,
  ⟨735, 596, 4, 8, 106⟩,
  ⟨735, 640, 4, 6, 70⟩,
  ⟨735, 641, 3, 8, 92⟩,
  ⟨735, 642, 4, 8, 92⟩,
  ⟨735, 644, 4, 8, 92⟩,
  ⟨735, 645, 3, 10, 104⟩,
  ⟨735, 648, 3, 8, 92⟩,
  ⟨735, 649, 3, 10, 102⟩,
  ⟨735, 650, 3, 10, 104⟩,
  ⟨735, 656, 4, 6, 90⟩,
  ⟨735, 657, 3, 9, 104⟩,
  ⟨735, 658, 3, 8, 106⟩,
  ⟨735, 660, 3, 9, 106⟩,
  ⟨735, 661, 3, 10, 112⟩,
  ⟨735, 704, 4, 6, 90⟩,
  ⟨735, 706, 3, 9, 106⟩,
  ⟨735, 708, 3, 8, 106⟩,
  ⟨735, 712, 3, 9, 104⟩,
  ⟨735, 714, 3, 10, 112⟩]

theorem erdos1011PriceS10A6L7EdgeRange735J0Keys : erdos1011PriceS10A6L7EdgeRange735J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange735J0Domain 735 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange735J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange735J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange735J0 {R J : Nat}
    (hR : 735 ≤ R ∧ R < 736) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 720)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange735J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange735J0Keys erdos1011PriceS10A6L7EdgeRange735J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange735J0
