import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange765J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 712))
def erdos1011PriceS10A6L7EdgeRange765J0Table : List Erdos1011PriceWitness := [
  ⟨765, 1, 4, 2, 44⟩,
  ⟨765, 4, 4, 2, 44⟩,
  ⟨765, 5, 4, 4, 70⟩,
  ⟨765, 8, 4, 4, 44⟩,
  ⟨765, 9, 4, 4, 70⟩,
  ⟨765, 16, 4, 4, 44⟩,
  ⟨765, 17, 4, 4, 70⟩,
  ⟨765, 20, 4, 4, 70⟩,
  ⟨765, 21, 4, 6, 90⟩,
  ⟨765, 32, 4, 4, 44⟩,
  ⟨765, 33, 4, 4, 70⟩,
  ⟨765, 36, 4, 4, 70⟩,
  ⟨765, 37, 4, 6, 90⟩,
  ⟨765, 40, 4, 6, 70⟩,
  ⟨765, 41, 4, 6, 90⟩,
  ⟨765, 64, 4, 4, 44⟩,
  ⟨765, 68, 4, 4, 70⟩,
  ⟨765, 72, 4, 6, 70⟩,
  ⟨765, 80, 4, 6, 70⟩,
  ⟨765, 84, 4, 6, 90⟩,
  ⟨765, 128, 4, 4, 44⟩,
  ⟨765, 129, 4, 4, 70⟩,
  ⟨765, 132, 4, 4, 70⟩,
  ⟨765, 133, 4, 6, 90⟩,
  ⟨765, 136, 4, 6, 70⟩,
  ⟨765, 137, 4, 6, 90⟩,
  ⟨765, 144, 4, 6, 70⟩,
  ⟨765, 145, 4, 6, 90⟩,
  ⟨765, 148, 4, 6, 90⟩,
  ⟨765, 149, 4, 8, 106⟩,
  ⟨765, 160, 4, 6, 70⟩,
  ⟨765, 161, 4, 6, 90⟩,
  ⟨765, 164, 4, 6, 90⟩,
  ⟨765, 165, 4, 8, 106⟩,
  ⟨765, 168, 4, 8, 92⟩,
  ⟨765, 169, 4, 8, 106⟩,
  ⟨765, 192, 4, 6, 70⟩,
  ⟨765, 196, 4, 6, 90⟩,
  ⟨765, 200, 4, 8, 92⟩,
  ⟨765, 208, 4, 8, 92⟩,
  ⟨765, 212, 4, 8, 106⟩,
  ⟨765, 512, 4, 4, 44⟩,
  ⟨765, 513, 4, 4, 70⟩,
  ⟨765, 516, 4, 4, 70⟩,
  ⟨765, 517, 4, 6, 90⟩,
  ⟨765, 520, 4, 6, 70⟩,
  ⟨765, 521, 4, 6, 90⟩,
  ⟨765, 528, 4, 6, 70⟩,
  ⟨765, 529, 4, 6, 90⟩,
  ⟨765, 532, 4, 6, 90⟩,
  ⟨765, 533, 4, 8, 106⟩,
  ⟨765, 544, 4, 6, 70⟩,
  ⟨765, 545, 4, 6, 90⟩,
  ⟨765, 548, 4, 6, 90⟩,
  ⟨765, 549, 4, 8, 106⟩,
  ⟨765, 552, 4, 8, 92⟩,
  ⟨765, 553, 4, 8, 106⟩,
  ⟨765, 576, 4, 6, 70⟩,
  ⟨765, 580, 4, 6, 90⟩,
  ⟨765, 584, 4, 8, 92⟩,
  ⟨765, 592, 4, 8, 92⟩,
  ⟨765, 596, 4, 8, 106⟩,
  ⟨765, 640, 4, 6, 70⟩,
  ⟨765, 641, 4, 6, 90⟩,
  ⟨765, 644, 4, 6, 90⟩,
  ⟨765, 645, 4, 8, 106⟩,
  ⟨765, 648, 3, 8, 92⟩,
  ⟨765, 649, 3, 9, 104⟩,
  ⟨765, 656, 4, 8, 92⟩,
  ⟨765, 657, 3, 8, 106⟩,
  ⟨765, 660, 3, 9, 106⟩,
  ⟨765, 661, 3, 10, 116⟩,
  ⟨765, 672, 4, 8, 92⟩,
  ⟨765, 673, 3, 9, 106⟩,
  ⟨765, 676, 3, 8, 106⟩,
  ⟨765, 677, 3, 10, 116⟩,
  ⟨765, 680, 3, 10, 104⟩,
  ⟨765, 681, 3, 10, 112⟩,
  ⟨765, 704, 3, 8, 92⟩,
  ⟨765, 708, 3, 9, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange765J0Keys : erdos1011PriceS10A6L7EdgeRange765J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange765J0Domain 765 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange765J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange765J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange765J0 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 712)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange765J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange765J0Keys erdos1011PriceS10A6L7EdgeRange765J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange765J0
