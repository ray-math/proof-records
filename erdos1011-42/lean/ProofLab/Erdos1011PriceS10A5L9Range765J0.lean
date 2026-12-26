import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range765J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 677))
def erdos1011PriceS10A5L9Range765J0Table : List Erdos1011PriceWitness := [
  ⟨765, 1, 4, 0, 40⟩,
  ⟨765, 4, 4, 2, 42⟩,
  ⟨765, 5, 4, 2, 66⟩,
  ⟨765, 8, 4, 4, 42⟩,
  ⟨765, 9, 4, 4, 66⟩,
  ⟨765, 16, 4, 4, 42⟩,
  ⟨765, 17, 4, 4, 66⟩,
  ⟨765, 20, 4, 4, 68⟩,
  ⟨765, 21, 4, 4, 86⟩,
  ⟨765, 32, 4, 4, 42⟩,
  ⟨765, 33, 4, 4, 66⟩,
  ⟨765, 36, 4, 4, 68⟩,
  ⟨765, 37, 4, 4, 86⟩,
  ⟨765, 40, 4, 6, 68⟩,
  ⟨765, 41, 4, 6, 86⟩,
  ⟨765, 64, 4, 4, 42⟩,
  ⟨765, 65, 4, 4, 66⟩,
  ⟨765, 68, 4, 4, 68⟩,
  ⟨765, 69, 4, 4, 86⟩,
  ⟨765, 72, 4, 6, 68⟩,
  ⟨765, 73, 4, 6, 86⟩,
  ⟨765, 80, 4, 6, 68⟩,
  ⟨765, 81, 4, 6, 86⟩,
  ⟨765, 84, 4, 6, 88⟩,
  ⟨765, 85, 4, 6, 100⟩,
  ⟨765, 128, 4, 2, 42⟩,
  ⟨765, 129, 4, 2, 66⟩,
  ⟨765, 132, 4, 4, 66⟩,
  ⟨765, 133, 4, 4, 84⟩,
  ⟨765, 136, 4, 4, 68⟩,
  ⟨765, 137, 4, 4, 86⟩,
  ⟨765, 144, 4, 4, 68⟩,
  ⟨765, 145, 4, 4, 86⟩,
  ⟨765, 148, 4, 6, 86⟩,
  ⟨765, 149, 4, 6, 98⟩,
  ⟨765, 160, 4, 4, 68⟩,
  ⟨765, 161, 4, 4, 86⟩,
  ⟨765, 164, 4, 6, 86⟩,
  ⟨765, 165, 4, 6, 98⟩,
  ⟨765, 168, 4, 6, 88⟩,
  ⟨765, 169, 4, 6, 100⟩,
  ⟨765, 512, 4, 4, 42⟩,
  ⟨765, 513, 4, 4, 66⟩,
  ⟨765, 516, 4, 4, 68⟩,
  ⟨765, 517, 4, 4, 86⟩,
  ⟨765, 520, 4, 6, 68⟩,
  ⟨765, 521, 3, 6, 86⟩,
  ⟨765, 528, 4, 6, 68⟩,
  ⟨765, 529, 4, 6, 86⟩,
  ⟨765, 532, 3, 7, 88⟩,
  ⟨765, 533, 3, 7, 99⟩,
  ⟨765, 544, 4, 6, 68⟩,
  ⟨765, 545, 4, 6, 86⟩,
  ⟨765, 548, 3, 6, 88⟩,
  ⟨765, 549, 3, 7, 99⟩,
  ⟨765, 552, 3, 8, 85⟩,
  ⟨765, 553, 3, 8, 96⟩,
  ⟨765, 576, 4, 6, 68⟩,
  ⟨765, 577, 3, 6, 86⟩,
  ⟨765, 580, 3, 7, 86⟩,
  ⟨765, 581, 3, 7, 97⟩,
  ⟨765, 584, 3, 8, 83⟩,
  ⟨765, 585, 2, 8, 94⟩,
  ⟨765, 592, 3, 8, 85⟩,
  ⟨765, 593, 3, 8, 96⟩,
  ⟨765, 596, 3, 8, 97⟩,
  ⟨765, 597, 3, 8, 104⟩,
  ⟨765, 640, 4, 4, 68⟩,
  ⟨765, 641, 4, 4, 86⟩,
  ⟨765, 644, 4, 6, 86⟩,
  ⟨765, 645, 4, 6, 98⟩,
  ⟨765, 648, 3, 7, 86⟩,
  ⟨765, 649, 3, 7, 97⟩,
  ⟨765, 656, 3, 6, 88⟩,
  ⟨765, 657, 3, 7, 99⟩,
  ⟨765, 660, 3, 7, 99⟩,
  ⟨765, 661, 3, 8, 106⟩,
  ⟨765, 672, 3, 7, 88⟩,
  ⟨765, 673, 3, 7, 99⟩,
  ⟨765, 676, 3, 7, 99⟩]

theorem erdos1011PriceS10A5L9Range765J0Keys : erdos1011PriceS10A5L9Range765J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range765J0Domain 765 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range765J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range765J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range765J0 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 677)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range765J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range765J0Keys erdos1011PriceS10A5L9Range765J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range765J0
