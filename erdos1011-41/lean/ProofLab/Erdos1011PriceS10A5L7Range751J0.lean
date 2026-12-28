import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range751J0Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 708))
def erdos1011PriceS10A5L7Range751J0Table : List Erdos1011PriceWitness := [
  ⟨751, 1, 4, 4, 44⟩,
  ⟨751, 2, 4, 4, 44⟩,
  ⟨751, 4, 4, 4, 44⟩,
  ⟨751, 5, 4, 6, 70⟩,
  ⟨751, 8, 4, 2, 44⟩,
  ⟨751, 9, 4, 4, 70⟩,
  ⟨751, 10, 4, 4, 70⟩,
  ⟨751, 32, 4, 2, 44⟩,
  ⟨751, 33, 4, 4, 70⟩,
  ⟨751, 34, 4, 4, 70⟩,
  ⟨751, 36, 4, 4, 70⟩,
  ⟨751, 37, 4, 6, 90⟩,
  ⟨751, 40, 4, 4, 70⟩,
  ⟨751, 41, 4, 6, 90⟩,
  ⟨751, 42, 4, 6, 90⟩,
  ⟨751, 64, 4, 4, 44⟩,
  ⟨751, 66, 4, 6, 70⟩,
  ⟨751, 68, 4, 6, 70⟩,
  ⟨751, 72, 4, 4, 70⟩,
  ⟨751, 74, 4, 6, 90⟩,
  ⟨751, 128, 4, 4, 44⟩,
  ⟨751, 129, 4, 6, 70⟩,
  ⟨751, 130, 4, 6, 70⟩,
  ⟨751, 132, 4, 6, 70⟩,
  ⟨751, 133, 4, 8, 92⟩,
  ⟨751, 136, 4, 4, 70⟩,
  ⟨751, 137, 4, 6, 90⟩,
  ⟨751, 138, 4, 6, 90⟩,
  ⟨751, 160, 4, 4, 70⟩,
  ⟨751, 161, 4, 6, 90⟩,
  ⟨751, 162, 4, 6, 90⟩,
  ⟨751, 164, 4, 6, 90⟩,
  ⟨751, 165, 4, 8, 106⟩,
  ⟨751, 168, 4, 6, 90⟩,
  ⟨751, 169, 4, 8, 106⟩,
  ⟨751, 170, 4, 8, 106⟩,
  ⟨751, 192, 4, 6, 70⟩,
  ⟨751, 194, 4, 8, 92⟩,
  ⟨751, 196, 3, 8, 92⟩,
  ⟨751, 200, 4, 6, 90⟩,
  ⟨751, 202, 4, 8, 106⟩,
  ⟨751, 512, 4, 4, 44⟩,
  ⟨751, 513, 4, 6, 70⟩,
  ⟨751, 514, 4, 6, 70⟩,
  ⟨751, 516, 4, 6, 70⟩,
  ⟨751, 517, 4, 8, 92⟩,
  ⟨751, 520, 4, 4, 70⟩,
  ⟨751, 521, 4, 6, 90⟩,
  ⟨751, 522, 4, 6, 90⟩,
  ⟨751, 544, 4, 4, 70⟩,
  ⟨751, 545, 4, 6, 90⟩,
  ⟨751, 546, 4, 6, 90⟩,
  ⟨751, 548, 4, 6, 90⟩,
  ⟨751, 549, 4, 8, 106⟩,
  ⟨751, 552, 4, 6, 90⟩,
  ⟨751, 553, 4, 8, 106⟩,
  ⟨751, 554, 4, 8, 106⟩,
  ⟨751, 576, 4, 6, 70⟩,
  ⟨751, 578, 4, 8, 92⟩,
  ⟨751, 580, 3, 8, 92⟩,
  ⟨751, 584, 4, 6, 90⟩,
  ⟨751, 586, 4, 8, 106⟩,
  ⟨751, 640, 4, 6, 70⟩,
  ⟨751, 641, 3, 8, 92⟩,
  ⟨751, 642, 3, 8, 92⟩,
  ⟨751, 644, 3, 8, 90⟩,
  ⟨751, 645, 3, 10, 102⟩,
  ⟨751, 648, 4, 6, 90⟩,
  ⟨751, 649, 3, 8, 104⟩,
  ⟨751, 650, 3, 8, 104⟩,
  ⟨751, 672, 4, 6, 90⟩,
  ⟨751, 673, 3, 8, 104⟩,
  ⟨751, 674, 3, 8, 104⟩,
  ⟨751, 676, 3, 8, 102⟩,
  ⟨751, 677, 3, 10, 108⟩,
  ⟨751, 680, 4, 8, 106⟩,
  ⟨751, 681, 3, 10, 114⟩,
  ⟨751, 682, 3, 10, 114⟩,
  ⟨751, 704, 3, 8, 90⟩,
  ⟨751, 706, 3, 10, 102⟩]

theorem erdos1011PriceS10A5L7Range751J0Keys : erdos1011PriceS10A5L7Range751J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range751J0Domain 751 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range751J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range751J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range751J0 {R J : Nat}
    (hR : 751 ≤ R ∧ R < 752) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 0 ≤ J ∧ J < 708)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range751J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range751J0Keys erdos1011PriceS10A5L7Range751J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range751J0
