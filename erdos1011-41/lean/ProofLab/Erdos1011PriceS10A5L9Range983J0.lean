import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range983J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A5L9Range983J0Table : List Erdos1011PriceWitness := [
  ⟨983, 1, 4, 4, 42⟩,
  ⟨983, 2, 4, 4, 42⟩,
  ⟨983, 4, 4, 2, 42⟩,
  ⟨983, 5, 4, 4, 68⟩,
  ⟨983, 16, 4, 0, 40⟩,
  ⟨983, 17, 4, 4, 66⟩,
  ⟨983, 18, 4, 4, 66⟩,
  ⟨983, 20, 4, 2, 66⟩,
  ⟨983, 21, 4, 4, 86⟩,
  ⟨983, 64, 4, 2, 42⟩,
  ⟨983, 65, 4, 4, 68⟩,
  ⟨983, 66, 4, 4, 68⟩,
  ⟨983, 68, 4, 4, 66⟩,
  ⟨983, 69, 4, 6, 86⟩,
  ⟨983, 80, 4, 2, 66⟩,
  ⟨983, 81, 4, 4, 86⟩,
  ⟨983, 82, 4, 4, 86⟩,
  ⟨983, 84, 4, 4, 84⟩,
  ⟨983, 85, 4, 6, 98⟩,
  ⟨983, 128, 4, 4, 42⟩,
  ⟨983, 129, 4, 6, 68⟩,
  ⟨983, 130, 4, 6, 68⟩,
  ⟨983, 132, 4, 4, 68⟩,
  ⟨983, 133, 4, 6, 88⟩,
  ⟨983, 144, 4, 4, 66⟩,
  ⟨983, 145, 4, 6, 86⟩,
  ⟨983, 146, 4, 6, 86⟩,
  ⟨983, 148, 4, 4, 86⟩,
  ⟨983, 149, 4, 6, 100⟩,
  ⟨983, 256, 4, 4, 42⟩,
  ⟨983, 258, 4, 6, 68⟩,
  ⟨983, 260, 4, 4, 68⟩,
  ⟨983, 272, 4, 4, 66⟩,
  ⟨983, 274, 4, 6, 86⟩,
  ⟨983, 276, 4, 4, 86⟩,
  ⟨983, 320, 4, 4, 68⟩,
  ⟨983, 322, 4, 6, 88⟩,
  ⟨983, 324, 4, 6, 86⟩,
  ⟨983, 336, 4, 4, 86⟩,
  ⟨983, 338, 4, 6, 100⟩,
  ⟨983, 340, 4, 6, 98⟩,
  ⟨983, 512, 4, 4, 42⟩,
  ⟨983, 513, 4, 6, 68⟩,
  ⟨983, 514, 4, 6, 68⟩,
  ⟨983, 516, 4, 4, 68⟩,
  ⟨983, 517, 3, 7, 88⟩,
  ⟨983, 528, 4, 4, 66⟩,
  ⟨983, 529, 4, 6, 86⟩,
  ⟨983, 530, 3, 6, 86⟩,
  ⟨983, 532, 4, 4, 86⟩,
  ⟨983, 533, 3, 7, 99⟩,
  ⟨983, 576, 4, 4, 68⟩,
  ⟨983, 577, 3, 6, 88⟩,
  ⟨983, 578, 3, 7, 86⟩,
  ⟨983, 580, 4, 6, 86⟩,
  ⟨983, 581, 3, 7, 99⟩,
  ⟨983, 592, 4, 4, 86⟩,
  ⟨983, 593, 3, 7, 99⟩,
  ⟨983, 594, 3, 7, 97⟩,
  ⟨983, 596, 4, 6, 98⟩,
  ⟨983, 597, 3, 8, 106⟩,
  ⟨983, 640, 4, 6, 68⟩,
  ⟨983, 641, 3, 8, 85⟩,
  ⟨983, 642, 3, 8, 83⟩,
  ⟨983, 644, 3, 7, 86⟩,
  ⟨983, 645, 3, 8, 97⟩,
  ⟨983, 656, 3, 6, 86⟩,
  ⟨983, 657, 3, 8, 96⟩,
  ⟨983, 658, 2, 8, 94⟩,
  ⟨983, 660, 3, 7, 97⟩,
  ⟨983, 661, 3, 8, 104⟩,
  ⟨983, 768, 4, 6, 68⟩,
  ⟨983, 770, 3, 8, 85⟩,
  ⟨983, 772, 3, 6, 88⟩,
  ⟨983, 784, 4, 6, 86⟩,
  ⟨983, 786, 3, 8, 96⟩,
  ⟨983, 788, 3, 7, 99⟩,
  ⟨983, 832, 3, 7, 88⟩,
  ⟨983, 834, 3, 8, 97⟩,
  ⟨983, 836, 3, 7, 99⟩]

theorem erdos1011PriceS10A5L9Range983J0Keys : erdos1011PriceS10A5L9Range983J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range983J0Domain 983 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range983J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range983J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range983J0 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range983J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range983J0Keys erdos1011PriceS10A5L9Range983J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range983J0
