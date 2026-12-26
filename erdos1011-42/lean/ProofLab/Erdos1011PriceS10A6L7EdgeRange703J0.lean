import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange703J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 680))
def erdos1011PriceS10A6L7EdgeRange703J0Table : List Erdos1011PriceWitness := [
  ⟨703, 1, 4, 2, 44⟩,
  ⟨703, 2, 4, 4, 44⟩,
  ⟨703, 4, 4, 4, 44⟩,
  ⟨703, 5, 4, 4, 70⟩,
  ⟨703, 8, 4, 4, 44⟩,
  ⟨703, 9, 4, 4, 70⟩,
  ⟨703, 10, 4, 6, 70⟩,
  ⟨703, 16, 4, 4, 44⟩,
  ⟨703, 17, 4, 4, 70⟩,
  ⟨703, 18, 4, 6, 70⟩,
  ⟨703, 20, 4, 6, 70⟩,
  ⟨703, 21, 4, 6, 90⟩,
  ⟨703, 32, 4, 2, 44⟩,
  ⟨703, 33, 4, 4, 70⟩,
  ⟨703, 34, 4, 4, 70⟩,
  ⟨703, 36, 4, 4, 70⟩,
  ⟨703, 37, 4, 6, 90⟩,
  ⟨703, 40, 4, 4, 70⟩,
  ⟨703, 41, 4, 6, 90⟩,
  ⟨703, 42, 4, 6, 90⟩,
  ⟨703, 128, 4, 4, 44⟩,
  ⟨703, 129, 4, 4, 70⟩,
  ⟨703, 130, 4, 6, 70⟩,
  ⟨703, 132, 4, 6, 70⟩,
  ⟨703, 133, 4, 6, 90⟩,
  ⟨703, 136, 4, 6, 70⟩,
  ⟨703, 137, 4, 6, 90⟩,
  ⟨703, 138, 4, 8, 92⟩,
  ⟨703, 144, 4, 6, 70⟩,
  ⟨703, 145, 4, 6, 90⟩,
  ⟨703, 146, 4, 8, 92⟩,
  ⟨703, 148, 4, 8, 92⟩,
  ⟨703, 149, 4, 8, 106⟩,
  ⟨703, 160, 4, 4, 70⟩,
  ⟨703, 161, 4, 6, 90⟩,
  ⟨703, 162, 4, 6, 90⟩,
  ⟨703, 164, 4, 6, 90⟩,
  ⟨703, 165, 4, 8, 106⟩,
  ⟨703, 168, 4, 6, 90⟩,
  ⟨703, 169, 4, 8, 106⟩,
  ⟨703, 170, 4, 8, 106⟩,
  ⟨703, 512, 4, 4, 44⟩,
  ⟨703, 513, 4, 4, 70⟩,
  ⟨703, 514, 4, 6, 70⟩,
  ⟨703, 516, 4, 6, 70⟩,
  ⟨703, 517, 4, 6, 90⟩,
  ⟨703, 520, 4, 6, 70⟩,
  ⟨703, 521, 4, 6, 90⟩,
  ⟨703, 522, 4, 8, 92⟩,
  ⟨703, 528, 4, 6, 70⟩,
  ⟨703, 529, 4, 6, 90⟩,
  ⟨703, 530, 4, 8, 92⟩,
  ⟨703, 532, 4, 8, 92⟩,
  ⟨703, 533, 4, 8, 106⟩,
  ⟨703, 544, 4, 4, 70⟩,
  ⟨703, 545, 4, 6, 90⟩,
  ⟨703, 546, 4, 6, 90⟩,
  ⟨703, 548, 4, 6, 90⟩,
  ⟨703, 549, 4, 8, 106⟩,
  ⟨703, 552, 4, 6, 90⟩,
  ⟨703, 553, 4, 8, 106⟩,
  ⟨703, 554, 4, 8, 106⟩,
  ⟨703, 640, 4, 6, 70⟩,
  ⟨703, 641, 4, 6, 90⟩,
  ⟨703, 642, 3, 8, 92⟩,
  ⟨703, 644, 4, 8, 92⟩,
  ⟨703, 645, 3, 9, 106⟩,
  ⟨703, 648, 4, 8, 92⟩,
  ⟨703, 649, 3, 8, 106⟩,
  ⟨703, 650, 3, 10, 104⟩,
  ⟨703, 656, 3, 8, 92⟩,
  ⟨703, 657, 3, 9, 104⟩,
  ⟨703, 658, 3, 10, 102⟩,
  ⟨703, 660, 3, 10, 104⟩,
  ⟨703, 661, 3, 10, 112⟩,
  ⟨703, 672, 4, 6, 90⟩,
  ⟨703, 673, 4, 8, 106⟩,
  ⟨703, 674, 3, 9, 104⟩,
  ⟨703, 676, 3, 8, 106⟩,
  ⟨703, 677, 3, 10, 116⟩]

theorem erdos1011PriceS10A6L7EdgeRange703J0Keys : erdos1011PriceS10A6L7EdgeRange703J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange703J0Domain 703 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange703J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange703J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange703J0 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 680)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange703J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange703J0Keys erdos1011PriceS10A6L7EdgeRange703J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange703J0
