import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1018J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 842))
def erdos1011PriceS10A5L9Range1018J0Table : List Erdos1011PriceWitness := [
  ⟨1018, 2, 4, 0, 40⟩,
  ⟨1018, 8, 4, 2, 42⟩,
  ⟨1018, 10, 4, 2, 66⟩,
  ⟨1018, 16, 4, 4, 42⟩,
  ⟨1018, 18, 4, 4, 66⟩,
  ⟨1018, 32, 4, 4, 42⟩,
  ⟨1018, 34, 4, 4, 66⟩,
  ⟨1018, 40, 4, 4, 68⟩,
  ⟨1018, 42, 4, 4, 86⟩,
  ⟨1018, 64, 4, 4, 42⟩,
  ⟨1018, 66, 4, 4, 66⟩,
  ⟨1018, 72, 4, 4, 68⟩,
  ⟨1018, 74, 4, 4, 86⟩,
  ⟨1018, 80, 4, 6, 68⟩,
  ⟨1018, 82, 4, 6, 86⟩,
  ⟨1018, 128, 4, 4, 42⟩,
  ⟨1018, 130, 4, 4, 66⟩,
  ⟨1018, 136, 4, 4, 68⟩,
  ⟨1018, 138, 4, 4, 86⟩,
  ⟨1018, 144, 4, 6, 68⟩,
  ⟨1018, 146, 4, 6, 86⟩,
  ⟨1018, 160, 4, 6, 68⟩,
  ⟨1018, 162, 4, 6, 86⟩,
  ⟨1018, 168, 4, 6, 88⟩,
  ⟨1018, 170, 4, 6, 100⟩,
  ⟨1018, 256, 4, 2, 42⟩,
  ⟨1018, 258, 4, 2, 66⟩,
  ⟨1018, 264, 4, 4, 66⟩,
  ⟨1018, 266, 4, 4, 84⟩,
  ⟨1018, 272, 4, 4, 68⟩,
  ⟨1018, 274, 4, 4, 86⟩,
  ⟨1018, 288, 4, 4, 68⟩,
  ⟨1018, 290, 4, 4, 86⟩,
  ⟨1018, 296, 4, 6, 86⟩,
  ⟨1018, 298, 4, 6, 98⟩,
  ⟨1018, 320, 4, 4, 68⟩,
  ⟨1018, 322, 4, 4, 86⟩,
  ⟨1018, 328, 4, 6, 86⟩,
  ⟨1018, 330, 4, 6, 98⟩,
  ⟨1018, 336, 4, 6, 88⟩,
  ⟨1018, 338, 4, 6, 100⟩,
  ⟨1018, 512, 4, 4, 42⟩,
  ⟨1018, 514, 4, 4, 66⟩,
  ⟨1018, 520, 4, 4, 68⟩,
  ⟨1018, 522, 4, 4, 86⟩,
  ⟨1018, 528, 4, 6, 68⟩,
  ⟨1018, 530, 3, 6, 86⟩,
  ⟨1018, 544, 4, 6, 68⟩,
  ⟨1018, 546, 4, 6, 86⟩,
  ⟨1018, 552, 3, 7, 88⟩,
  ⟨1018, 554, 3, 7, 99⟩,
  ⟨1018, 576, 4, 6, 68⟩,
  ⟨1018, 578, 4, 6, 86⟩,
  ⟨1018, 584, 3, 6, 88⟩,
  ⟨1018, 586, 3, 7, 99⟩,
  ⟨1018, 592, 3, 8, 85⟩,
  ⟨1018, 594, 3, 8, 96⟩,
  ⟨1018, 640, 4, 6, 68⟩,
  ⟨1018, 642, 3, 6, 86⟩,
  ⟨1018, 648, 3, 7, 86⟩,
  ⟨1018, 650, 3, 7, 97⟩,
  ⟨1018, 656, 3, 8, 83⟩,
  ⟨1018, 658, 2, 8, 94⟩,
  ⟨1018, 672, 3, 8, 85⟩,
  ⟨1018, 674, 3, 8, 96⟩,
  ⟨1018, 680, 3, 8, 97⟩,
  ⟨1018, 682, 3, 8, 104⟩,
  ⟨1018, 768, 4, 4, 68⟩,
  ⟨1018, 770, 4, 4, 86⟩,
  ⟨1018, 776, 4, 6, 86⟩,
  ⟨1018, 778, 4, 6, 98⟩,
  ⟨1018, 784, 3, 7, 86⟩,
  ⟨1018, 786, 3, 7, 97⟩,
  ⟨1018, 800, 3, 6, 88⟩,
  ⟨1018, 802, 3, 7, 99⟩,
  ⟨1018, 808, 3, 7, 99⟩,
  ⟨1018, 810, 3, 8, 106⟩,
  ⟨1018, 832, 3, 7, 88⟩,
  ⟨1018, 834, 3, 7, 99⟩,
  ⟨1018, 840, 3, 7, 99⟩]

theorem erdos1011PriceS10A5L9Range1018J0Keys : erdos1011PriceS10A5L9Range1018J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1018J0Domain 1018 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1018J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1018J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1018J0 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 842)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1018J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1018J0Keys erdos1011PriceS10A5L9Range1018J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1018J0
