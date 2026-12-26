import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1013J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 836))
def erdos1011PriceS10A5L9Range1013J0Table : List Erdos1011PriceWitness := [
  ⟨1013, 1, 4, 2, 42⟩,
  ⟨1013, 4, 4, 0, 40⟩,
  ⟨1013, 5, 4, 2, 66⟩,
  ⟨1013, 16, 4, 2, 42⟩,
  ⟨1013, 17, 4, 4, 66⟩,
  ⟨1013, 20, 4, 2, 66⟩,
  ⟨1013, 21, 4, 4, 84⟩,
  ⟨1013, 32, 4, 4, 42⟩,
  ⟨1013, 33, 4, 4, 68⟩,
  ⟨1013, 36, 4, 4, 66⟩,
  ⟨1013, 37, 4, 4, 86⟩,
  ⟨1013, 64, 4, 4, 42⟩,
  ⟨1013, 65, 4, 4, 68⟩,
  ⟨1013, 68, 4, 4, 66⟩,
  ⟨1013, 69, 4, 4, 86⟩,
  ⟨1013, 80, 4, 4, 68⟩,
  ⟨1013, 81, 4, 6, 86⟩,
  ⟨1013, 84, 4, 4, 86⟩,
  ⟨1013, 85, 4, 6, 98⟩,
  ⟨1013, 128, 4, 4, 42⟩,
  ⟨1013, 129, 4, 4, 68⟩,
  ⟨1013, 132, 4, 4, 66⟩,
  ⟨1013, 133, 4, 4, 86⟩,
  ⟨1013, 144, 4, 4, 68⟩,
  ⟨1013, 145, 4, 6, 86⟩,
  ⟨1013, 148, 4, 4, 86⟩,
  ⟨1013, 149, 4, 6, 98⟩,
  ⟨1013, 160, 4, 6, 68⟩,
  ⟨1013, 161, 4, 6, 88⟩,
  ⟨1013, 164, 4, 6, 86⟩,
  ⟨1013, 165, 4, 6, 100⟩,
  ⟨1013, 256, 4, 4, 42⟩,
  ⟨1013, 260, 4, 4, 66⟩,
  ⟨1013, 272, 4, 4, 68⟩,
  ⟨1013, 276, 4, 4, 86⟩,
  ⟨1013, 288, 4, 6, 68⟩,
  ⟨1013, 292, 4, 6, 86⟩,
  ⟨1013, 320, 4, 6, 68⟩,
  ⟨1013, 324, 4, 6, 86⟩,
  ⟨1013, 336, 4, 6, 88⟩,
  ⟨1013, 340, 4, 6, 100⟩,
  ⟨1013, 512, 4, 4, 42⟩,
  ⟨1013, 513, 4, 4, 68⟩,
  ⟨1013, 516, 4, 4, 66⟩,
  ⟨1013, 517, 4, 4, 86⟩,
  ⟨1013, 528, 4, 4, 68⟩,
  ⟨1013, 529, 4, 6, 86⟩,
  ⟨1013, 532, 4, 4, 86⟩,
  ⟨1013, 533, 4, 6, 98⟩,
  ⟨1013, 544, 4, 6, 68⟩,
  ⟨1013, 545, 3, 7, 86⟩,
  ⟨1013, 548, 3, 6, 86⟩,
  ⟨1013, 549, 3, 7, 97⟩,
  ⟨1013, 576, 4, 6, 68⟩,
  ⟨1013, 577, 3, 6, 88⟩,
  ⟨1013, 580, 4, 6, 86⟩,
  ⟨1013, 581, 3, 7, 99⟩,
  ⟨1013, 592, 3, 7, 88⟩,
  ⟨1013, 593, 3, 7, 99⟩,
  ⟨1013, 596, 3, 7, 99⟩,
  ⟨1013, 597, 3, 8, 106⟩,
  ⟨1013, 640, 4, 6, 68⟩,
  ⟨1013, 641, 3, 7, 88⟩,
  ⟨1013, 644, 4, 6, 86⟩,
  ⟨1013, 645, 3, 7, 99⟩,
  ⟨1013, 656, 3, 6, 88⟩,
  ⟨1013, 657, 3, 7, 99⟩,
  ⟨1013, 660, 3, 7, 99⟩,
  ⟨1013, 661, 3, 8, 106⟩,
  ⟨1013, 672, 3, 8, 85⟩,
  ⟨1013, 673, 3, 8, 97⟩,
  ⟨1013, 676, 3, 8, 96⟩,
  ⟨1013, 677, 3, 8, 104⟩,
  ⟨1013, 768, 4, 6, 68⟩,
  ⟨1013, 772, 3, 6, 86⟩,
  ⟨1013, 784, 3, 7, 86⟩,
  ⟨1013, 788, 3, 7, 97⟩,
  ⟨1013, 800, 3, 8, 83⟩,
  ⟨1013, 804, 2, 8, 94⟩,
  ⟨1013, 832, 3, 8, 85⟩]

theorem erdos1011PriceS10A5L9Range1013J0Keys : erdos1011PriceS10A5L9Range1013J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1013J0Domain 1013 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1013J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1013J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1013J0 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 836)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1013J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1013J0Keys erdos1011PriceS10A5L9Range1013J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1013J0
