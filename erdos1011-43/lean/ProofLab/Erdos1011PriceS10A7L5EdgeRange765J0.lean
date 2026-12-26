import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange765J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A7L5EdgeRange765J0Table : List Erdos1011PriceWitness := [
  ⟨765, 1, 4, 2, 44⟩,
  ⟨765, 4, 4, 2, 44⟩,
  ⟨765, 5, 4, 4, 70⟩,
  ⟨765, 8, 4, 4, 44⟩,
  ⟨765, 9, 4, 4, 70⟩,
  ⟨765, 16, 4, 4, 44⟩,
  ⟨765, 20, 4, 4, 70⟩,
  ⟨765, 32, 4, 4, 44⟩,
  ⟨765, 33, 4, 4, 70⟩,
  ⟨765, 36, 4, 4, 70⟩,
  ⟨765, 37, 4, 6, 90⟩,
  ⟨765, 40, 4, 6, 70⟩,
  ⟨765, 41, 4, 6, 90⟩,
  ⟨765, 48, 4, 6, 70⟩,
  ⟨765, 52, 4, 6, 90⟩,
  ⟨765, 64, 4, 4, 44⟩,
  ⟨765, 65, 4, 4, 70⟩,
  ⟨765, 68, 4, 4, 70⟩,
  ⟨765, 69, 4, 6, 90⟩,
  ⟨765, 72, 4, 6, 70⟩,
  ⟨765, 73, 4, 6, 90⟩,
  ⟨765, 80, 4, 6, 70⟩,
  ⟨765, 84, 4, 6, 90⟩,
  ⟨765, 96, 4, 6, 70⟩,
  ⟨765, 97, 4, 6, 90⟩,
  ⟨765, 100, 4, 6, 90⟩,
  ⟨765, 101, 4, 8, 106⟩,
  ⟨765, 104, 4, 8, 92⟩,
  ⟨765, 105, 4, 8, 106⟩,
  ⟨765, 112, 4, 8, 92⟩,
  ⟨765, 116, 4, 8, 106⟩,
  ⟨765, 128, 4, 4, 44⟩,
  ⟨765, 129, 4, 4, 70⟩,
  ⟨765, 132, 4, 4, 70⟩,
  ⟨765, 133, 4, 6, 90⟩,
  ⟨765, 136, 4, 6, 70⟩,
  ⟨765, 137, 4, 6, 90⟩,
  ⟨765, 144, 4, 6, 70⟩,
  ⟨765, 148, 4, 6, 90⟩,
  ⟨765, 160, 4, 6, 70⟩,
  ⟨765, 161, 4, 6, 90⟩,
  ⟨765, 164, 4, 6, 90⟩,
  ⟨765, 165, 4, 8, 106⟩,
  ⟨765, 168, 4, 8, 92⟩,
  ⟨765, 169, 4, 8, 106⟩,
  ⟨765, 176, 4, 8, 92⟩,
  ⟨765, 180, 4, 8, 106⟩,
  ⟨765, 192, 4, 6, 70⟩,
  ⟨765, 193, 4, 6, 90⟩,
  ⟨765, 196, 4, 6, 90⟩,
  ⟨765, 197, 4, 8, 106⟩,
  ⟨765, 200, 4, 8, 92⟩,
  ⟨765, 201, 4, 8, 106⟩,
  ⟨765, 208, 4, 8, 92⟩,
  ⟨765, 212, 4, 8, 106⟩,
  ⟨765, 224, 4, 8, 92⟩,
  ⟨765, 225, 3, 9, 106⟩,
  ⟨765, 228, 3, 9, 106⟩,
  ⟨765, 229, 3, 10, 117⟩,
  ⟨765, 232, 3, 10, 105⟩,
  ⟨765, 233, 3, 10, 114⟩,
  ⟨765, 240, 3, 10, 105⟩,
  ⟨765, 244, 3, 10, 114⟩,
  ⟨765, 512, 4, 4, 44⟩,
  ⟨765, 513, 4, 4, 70⟩,
  ⟨765, 516, 4, 4, 70⟩,
  ⟨765, 517, 4, 6, 90⟩,
  ⟨765, 520, 4, 6, 70⟩,
  ⟨765, 521, 4, 6, 90⟩,
  ⟨765, 528, 4, 6, 70⟩,
  ⟨765, 532, 4, 6, 90⟩,
  ⟨765, 544, 4, 6, 70⟩,
  ⟨765, 545, 4, 6, 90⟩,
  ⟨765, 548, 4, 6, 90⟩,
  ⟨765, 549, 4, 8, 106⟩,
  ⟨765, 552, 4, 8, 92⟩,
  ⟨765, 553, 4, 8, 106⟩,
  ⟨765, 560, 4, 8, 92⟩,
  ⟨765, 564, 4, 8, 106⟩,
  ⟨765, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange765J0Keys : erdos1011PriceS10A7L5EdgeRange765J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange765J0Domain 765 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange765J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange765J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange765J0 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange765J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange765J0Keys erdos1011PriceS10A7L5EdgeRange765J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange765J0
