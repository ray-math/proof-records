import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange763J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 714))
def erdos1011PriceS10A6L7EdgeRange763J0Table : List Erdos1011PriceWitness := [
  ⟨763, 1, 4, 4, 44⟩,
  ⟨763, 2, 4, 2, 44⟩,
  ⟨763, 8, 4, 2, 44⟩,
  ⟨763, 9, 4, 4, 70⟩,
  ⟨763, 10, 4, 4, 70⟩,
  ⟨763, 16, 4, 4, 44⟩,
  ⟨763, 17, 4, 6, 70⟩,
  ⟨763, 18, 4, 4, 70⟩,
  ⟨763, 32, 4, 4, 44⟩,
  ⟨763, 33, 4, 6, 70⟩,
  ⟨763, 34, 4, 4, 70⟩,
  ⟨763, 40, 4, 4, 70⟩,
  ⟨763, 41, 4, 6, 90⟩,
  ⟨763, 42, 4, 6, 90⟩,
  ⟨763, 64, 4, 4, 44⟩,
  ⟨763, 66, 4, 4, 70⟩,
  ⟨763, 72, 4, 4, 70⟩,
  ⟨763, 74, 4, 6, 90⟩,
  ⟨763, 80, 4, 6, 70⟩,
  ⟨763, 82, 4, 6, 90⟩,
  ⟨763, 128, 4, 4, 44⟩,
  ⟨763, 129, 4, 6, 70⟩,
  ⟨763, 130, 4, 4, 70⟩,
  ⟨763, 136, 4, 4, 70⟩,
  ⟨763, 137, 4, 6, 90⟩,
  ⟨763, 138, 4, 6, 90⟩,
  ⟨763, 144, 4, 6, 70⟩,
  ⟨763, 145, 4, 8, 92⟩,
  ⟨763, 146, 4, 6, 90⟩,
  ⟨763, 160, 4, 6, 70⟩,
  ⟨763, 161, 4, 8, 92⟩,
  ⟨763, 162, 4, 6, 90⟩,
  ⟨763, 168, 4, 6, 90⟩,
  ⟨763, 169, 4, 8, 106⟩,
  ⟨763, 170, 4, 8, 106⟩,
  ⟨763, 192, 4, 6, 70⟩,
  ⟨763, 194, 4, 6, 90⟩,
  ⟨763, 200, 4, 6, 90⟩,
  ⟨763, 202, 4, 8, 106⟩,
  ⟨763, 208, 4, 8, 92⟩,
  ⟨763, 210, 4, 8, 106⟩,
  ⟨763, 512, 4, 4, 44⟩,
  ⟨763, 513, 4, 6, 70⟩,
  ⟨763, 514, 4, 4, 70⟩,
  ⟨763, 520, 4, 4, 70⟩,
  ⟨763, 521, 4, 6, 90⟩,
  ⟨763, 522, 4, 6, 90⟩,
  ⟨763, 528, 4, 6, 70⟩,
  ⟨763, 529, 4, 8, 92⟩,
  ⟨763, 530, 4, 6, 90⟩,
  ⟨763, 544, 4, 6, 70⟩,
  ⟨763, 545, 4, 8, 92⟩,
  ⟨763, 546, 4, 6, 90⟩,
  ⟨763, 552, 4, 6, 90⟩,
  ⟨763, 553, 4, 8, 106⟩,
  ⟨763, 554, 4, 8, 106⟩,
  ⟨763, 576, 4, 6, 70⟩,
  ⟨763, 578, 4, 6, 90⟩,
  ⟨763, 584, 4, 6, 90⟩,
  ⟨763, 586, 4, 8, 106⟩,
  ⟨763, 592, 4, 8, 92⟩,
  ⟨763, 594, 4, 8, 106⟩,
  ⟨763, 640, 4, 6, 70⟩,
  ⟨763, 641, 3, 8, 92⟩,
  ⟨763, 642, 4, 6, 90⟩,
  ⟨763, 648, 4, 6, 90⟩,
  ⟨763, 649, 3, 9, 104⟩,
  ⟨763, 650, 4, 8, 106⟩,
  ⟨763, 656, 3, 8, 92⟩,
  ⟨763, 657, 3, 10, 102⟩,
  ⟨763, 658, 3, 9, 104⟩,
  ⟨763, 672, 4, 8, 92⟩,
  ⟨763, 673, 3, 10, 104⟩,
  ⟨763, 674, 3, 8, 106⟩,
  ⟨763, 680, 3, 9, 106⟩,
  ⟨763, 681, 3, 10, 112⟩,
  ⟨763, 682, 3, 10, 116⟩,
  ⟨763, 704, 4, 8, 92⟩,
  ⟨763, 706, 3, 9, 106⟩,
  ⟨763, 712, 3, 8, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange763J0Keys : erdos1011PriceS10A6L7EdgeRange763J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange763J0Domain 763 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange763J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange763J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange763J0 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 714)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange763J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange763J0Keys erdos1011PriceS10A6L7EdgeRange763J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange763J0
