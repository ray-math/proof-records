import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1003J0Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 834))
def erdos1011PriceS10A5L9Range1003J0Table : List Erdos1011PriceWitness := [
  ⟨1003, 1, 4, 4, 42⟩,
  ⟨1003, 2, 4, 2, 42⟩,
  ⟨1003, 8, 4, 0, 40⟩,
  ⟨1003, 9, 4, 4, 66⟩,
  ⟨1003, 10, 4, 2, 66⟩,
  ⟨1003, 32, 4, 2, 42⟩,
  ⟨1003, 33, 4, 4, 68⟩,
  ⟨1003, 34, 4, 4, 66⟩,
  ⟨1003, 40, 4, 2, 66⟩,
  ⟨1003, 41, 4, 4, 86⟩,
  ⟨1003, 42, 4, 4, 84⟩,
  ⟨1003, 64, 4, 4, 42⟩,
  ⟨1003, 65, 4, 6, 68⟩,
  ⟨1003, 66, 4, 4, 68⟩,
  ⟨1003, 72, 4, 4, 66⟩,
  ⟨1003, 73, 4, 6, 86⟩,
  ⟨1003, 74, 4, 4, 86⟩,
  ⟨1003, 128, 4, 4, 42⟩,
  ⟨1003, 129, 4, 6, 68⟩,
  ⟨1003, 130, 4, 4, 68⟩,
  ⟨1003, 136, 4, 4, 66⟩,
  ⟨1003, 137, 4, 6, 86⟩,
  ⟨1003, 138, 4, 4, 86⟩,
  ⟨1003, 160, 4, 4, 68⟩,
  ⟨1003, 161, 4, 6, 88⟩,
  ⟨1003, 162, 4, 6, 86⟩,
  ⟨1003, 168, 4, 4, 86⟩,
  ⟨1003, 169, 4, 6, 100⟩,
  ⟨1003, 170, 4, 6, 98⟩,
  ⟨1003, 256, 4, 4, 42⟩,
  ⟨1003, 258, 4, 4, 68⟩,
  ⟨1003, 264, 4, 4, 66⟩,
  ⟨1003, 266, 4, 4, 86⟩,
  ⟨1003, 288, 4, 4, 68⟩,
  ⟨1003, 290, 4, 6, 86⟩,
  ⟨1003, 296, 4, 4, 86⟩,
  ⟨1003, 298, 4, 6, 98⟩,
  ⟨1003, 320, 4, 6, 68⟩,
  ⟨1003, 322, 4, 6, 88⟩,
  ⟨1003, 328, 4, 6, 86⟩,
  ⟨1003, 330, 4, 6, 100⟩,
  ⟨1003, 512, 4, 4, 42⟩,
  ⟨1003, 513, 4, 6, 68⟩,
  ⟨1003, 514, 4, 4, 68⟩,
  ⟨1003, 520, 4, 4, 66⟩,
  ⟨1003, 521, 3, 6, 86⟩,
  ⟨1003, 522, 4, 4, 86⟩,
  ⟨1003, 544, 4, 4, 68⟩,
  ⟨1003, 545, 3, 7, 86⟩,
  ⟨1003, 546, 4, 6, 86⟩,
  ⟨1003, 552, 4, 4, 86⟩,
  ⟨1003, 553, 3, 7, 97⟩,
  ⟨1003, 554, 4, 6, 98⟩,
  ⟨1003, 576, 4, 6, 68⟩,
  ⟨1003, 577, 3, 8, 83⟩,
  ⟨1003, 578, 3, 7, 86⟩,
  ⟨1003, 584, 3, 6, 86⟩,
  ⟨1003, 585, 2, 8, 94⟩,
  ⟨1003, 586, 3, 7, 97⟩,
  ⟨1003, 640, 4, 6, 68⟩,
  ⟨1003, 641, 3, 8, 85⟩,
  ⟨1003, 642, 3, 6, 88⟩,
  ⟨1003, 648, 4, 6, 86⟩,
  ⟨1003, 649, 3, 8, 96⟩,
  ⟨1003, 650, 3, 7, 99⟩,
  ⟨1003, 672, 3, 7, 88⟩,
  ⟨1003, 673, 3, 8, 97⟩,
  ⟨1003, 674, 3, 7, 99⟩,
  ⟨1003, 680, 3, 7, 99⟩,
  ⟨1003, 681, 3, 8, 104⟩,
  ⟨1003, 682, 3, 8, 106⟩,
  ⟨1003, 768, 4, 6, 68⟩,
  ⟨1003, 770, 3, 7, 88⟩,
  ⟨1003, 776, 4, 6, 86⟩,
  ⟨1003, 778, 3, 7, 99⟩,
  ⟨1003, 800, 3, 6, 88⟩,
  ⟨1003, 802, 3, 7, 99⟩,
  ⟨1003, 808, 3, 7, 99⟩,
  ⟨1003, 810, 3, 8, 106⟩,
  ⟨1003, 832, 3, 8, 85⟩]

theorem erdos1011PriceS10A5L9Range1003J0Keys : erdos1011PriceS10A5L9Range1003J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1003J0Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1003J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1003J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1003J0 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 0 ≤ J ∧ J < 834)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1003J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1003J0Keys erdos1011PriceS10A5L9Range1003J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1003J0
