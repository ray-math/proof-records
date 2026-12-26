import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range703J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 680))
def erdos1011PriceS10A5L9Range703J0Table : List Erdos1011PriceWitness := [
  ⟨703, 1, 4, 2, 42⟩,
  ⟨703, 2, 4, 4, 42⟩,
  ⟨703, 4, 4, 4, 42⟩,
  ⟨703, 5, 4, 4, 68⟩,
  ⟨703, 8, 4, 4, 42⟩,
  ⟨703, 9, 4, 4, 68⟩,
  ⟨703, 10, 4, 6, 68⟩,
  ⟨703, 16, 4, 4, 42⟩,
  ⟨703, 17, 4, 4, 68⟩,
  ⟨703, 18, 4, 6, 68⟩,
  ⟨703, 20, 4, 6, 68⟩,
  ⟨703, 21, 4, 6, 88⟩,
  ⟨703, 32, 4, 2, 42⟩,
  ⟨703, 33, 4, 4, 66⟩,
  ⟨703, 34, 4, 4, 68⟩,
  ⟨703, 36, 4, 4, 68⟩,
  ⟨703, 37, 4, 6, 86⟩,
  ⟨703, 40, 4, 4, 68⟩,
  ⟨703, 41, 4, 6, 86⟩,
  ⟨703, 42, 4, 6, 88⟩,
  ⟨703, 128, 4, 0, 40⟩,
  ⟨703, 129, 4, 2, 66⟩,
  ⟨703, 130, 4, 4, 66⟩,
  ⟨703, 132, 4, 4, 66⟩,
  ⟨703, 133, 4, 4, 86⟩,
  ⟨703, 136, 4, 4, 66⟩,
  ⟨703, 137, 4, 4, 86⟩,
  ⟨703, 138, 4, 6, 86⟩,
  ⟨703, 144, 4, 4, 66⟩,
  ⟨703, 145, 4, 4, 86⟩,
  ⟨703, 146, 4, 6, 86⟩,
  ⟨703, 148, 4, 6, 86⟩,
  ⟨703, 149, 4, 6, 100⟩,
  ⟨703, 160, 4, 2, 66⟩,
  ⟨703, 161, 4, 4, 84⟩,
  ⟨703, 162, 4, 4, 86⟩,
  ⟨703, 164, 4, 4, 86⟩,
  ⟨703, 165, 4, 6, 98⟩,
  ⟨703, 168, 4, 4, 86⟩,
  ⟨703, 169, 4, 6, 98⟩,
  ⟨703, 170, 4, 6, 100⟩,
  ⟨703, 512, 4, 4, 42⟩,
  ⟨703, 513, 4, 4, 68⟩,
  ⟨703, 514, 4, 6, 68⟩,
  ⟨703, 516, 4, 6, 68⟩,
  ⟨703, 517, 3, 7, 88⟩,
  ⟨703, 520, 4, 6, 68⟩,
  ⟨703, 521, 3, 6, 88⟩,
  ⟨703, 522, 3, 8, 85⟩,
  ⟨703, 528, 4, 6, 68⟩,
  ⟨703, 529, 3, 7, 86⟩,
  ⟨703, 530, 3, 8, 83⟩,
  ⟨703, 532, 3, 8, 85⟩,
  ⟨703, 533, 3, 8, 97⟩,
  ⟨703, 544, 4, 4, 68⟩,
  ⟨703, 545, 4, 6, 86⟩,
  ⟨703, 546, 3, 7, 86⟩,
  ⟨703, 548, 3, 6, 88⟩,
  ⟨703, 549, 3, 7, 99⟩,
  ⟨703, 552, 3, 7, 88⟩,
  ⟨703, 553, 3, 7, 99⟩,
  ⟨703, 554, 3, 8, 97⟩,
  ⟨703, 640, 4, 4, 66⟩,
  ⟨703, 641, 4, 4, 86⟩,
  ⟨703, 642, 3, 6, 86⟩,
  ⟨703, 644, 4, 6, 86⟩,
  ⟨703, 645, 3, 7, 99⟩,
  ⟨703, 648, 4, 6, 86⟩,
  ⟨703, 649, 3, 7, 99⟩,
  ⟨703, 650, 3, 8, 96⟩,
  ⟨703, 656, 3, 6, 86⟩,
  ⟨703, 657, 3, 7, 97⟩,
  ⟨703, 658, 2, 8, 94⟩,
  ⟨703, 660, 3, 8, 96⟩,
  ⟨703, 661, 3, 8, 104⟩,
  ⟨703, 672, 4, 4, 86⟩,
  ⟨703, 673, 4, 6, 98⟩,
  ⟨703, 674, 3, 7, 97⟩,
  ⟨703, 676, 3, 7, 99⟩,
  ⟨703, 677, 3, 8, 106⟩]

theorem erdos1011PriceS10A5L9Range703J0Keys : erdos1011PriceS10A5L9Range703J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range703J0Domain 703 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range703J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range703J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range703J0 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 680)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range703J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range703J0Keys erdos1011PriceS10A5L9Range703J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range703J0
