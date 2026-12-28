import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range759J0Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 720))
def erdos1011PriceS10A5L7Range759J0Table : List Erdos1011PriceWitness := [
  ⟨759, 1, 4, 4, 44⟩,
  ⟨759, 2, 4, 4, 44⟩,
  ⟨759, 4, 4, 2, 44⟩,
  ⟨759, 5, 4, 4, 70⟩,
  ⟨759, 16, 4, 2, 44⟩,
  ⟨759, 17, 4, 4, 70⟩,
  ⟨759, 18, 4, 4, 70⟩,
  ⟨759, 20, 4, 4, 70⟩,
  ⟨759, 21, 4, 6, 90⟩,
  ⟨759, 32, 4, 4, 44⟩,
  ⟨759, 33, 4, 6, 70⟩,
  ⟨759, 34, 4, 6, 70⟩,
  ⟨759, 36, 4, 4, 70⟩,
  ⟨759, 37, 4, 6, 90⟩,
  ⟨759, 64, 4, 4, 44⟩,
  ⟨759, 66, 4, 6, 70⟩,
  ⟨759, 68, 4, 4, 70⟩,
  ⟨759, 80, 4, 4, 70⟩,
  ⟨759, 82, 4, 6, 90⟩,
  ⟨759, 84, 4, 6, 90⟩,
  ⟨759, 128, 4, 4, 44⟩,
  ⟨759, 129, 4, 6, 70⟩,
  ⟨759, 130, 4, 6, 70⟩,
  ⟨759, 132, 4, 4, 70⟩,
  ⟨759, 133, 4, 6, 90⟩,
  ⟨759, 144, 4, 4, 70⟩,
  ⟨759, 145, 4, 6, 90⟩,
  ⟨759, 146, 4, 6, 90⟩,
  ⟨759, 148, 4, 6, 90⟩,
  ⟨759, 149, 4, 8, 106⟩,
  ⟨759, 160, 4, 6, 70⟩,
  ⟨759, 161, 4, 8, 92⟩,
  ⟨759, 162, 3, 8, 92⟩,
  ⟨759, 164, 4, 6, 90⟩,
  ⟨759, 165, 4, 8, 106⟩,
  ⟨759, 192, 4, 6, 70⟩,
  ⟨759, 194, 4, 8, 92⟩,
  ⟨759, 196, 4, 6, 90⟩,
  ⟨759, 208, 4, 6, 90⟩,
  ⟨759, 210, 4, 8, 106⟩,
  ⟨759, 212, 4, 8, 106⟩,
  ⟨759, 512, 4, 4, 44⟩,
  ⟨759, 513, 4, 6, 70⟩,
  ⟨759, 514, 4, 6, 70⟩,
  ⟨759, 516, 4, 4, 70⟩,
  ⟨759, 517, 4, 6, 90⟩,
  ⟨759, 528, 4, 4, 70⟩,
  ⟨759, 529, 4, 6, 90⟩,
  ⟨759, 530, 4, 6, 90⟩,
  ⟨759, 532, 4, 6, 90⟩,
  ⟨759, 533, 4, 8, 106⟩,
  ⟨759, 544, 4, 6, 70⟩,
  ⟨759, 545, 4, 8, 92⟩,
  ⟨759, 546, 3, 8, 92⟩,
  ⟨759, 548, 4, 6, 90⟩,
  ⟨759, 549, 4, 8, 106⟩,
  ⟨759, 576, 4, 6, 70⟩,
  ⟨759, 578, 4, 8, 92⟩,
  ⟨759, 580, 4, 6, 90⟩,
  ⟨759, 592, 4, 6, 90⟩,
  ⟨759, 594, 4, 8, 106⟩,
  ⟨759, 596, 4, 8, 106⟩,
  ⟨759, 640, 4, 6, 70⟩,
  ⟨759, 641, 3, 8, 92⟩,
  ⟨759, 642, 3, 8, 90⟩,
  ⟨759, 644, 4, 6, 90⟩,
  ⟨759, 645, 3, 8, 104⟩,
  ⟨759, 656, 4, 6, 90⟩,
  ⟨759, 657, 3, 8, 104⟩,
  ⟨759, 658, 3, 8, 102⟩,
  ⟨759, 660, 4, 8, 106⟩,
  ⟨759, 661, 3, 10, 114⟩,
  ⟨759, 672, 3, 8, 90⟩,
  ⟨759, 673, 3, 10, 102⟩,
  ⟨759, 674, 3, 10, 100⟩,
  ⟨759, 676, 3, 8, 102⟩,
  ⟨759, 677, 3, 10, 108⟩,
  ⟨759, 704, 3, 8, 92⟩,
  ⟨759, 706, 3, 10, 102⟩,
  ⟨759, 708, 3, 8, 104⟩]

theorem erdos1011PriceS10A5L7Range759J0Keys : erdos1011PriceS10A5L7Range759J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range759J0Domain 759 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range759J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range759J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range759J0 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 0 ≤ J ∧ J < 720)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range759J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range759J0Keys erdos1011PriceS10A5L7Range759J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range759J0
