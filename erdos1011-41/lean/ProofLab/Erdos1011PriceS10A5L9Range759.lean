import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range759Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range759Table : List Erdos1011PriceWitness := [
  ⟨759, 1, 4, 2, 40⟩,
  ⟨759, 2, 4, 4, 40⟩,
  ⟨759, 4, 4, 2, 40⟩,
  ⟨759, 5, 4, 4, 64⟩,
  ⟨759, 16, 4, 2, 40⟩,
  ⟨759, 17, 4, 4, 64⟩,
  ⟨759, 18, 4, 4, 66⟩,
  ⟨759, 20, 4, 4, 66⟩,
  ⟨759, 21, 4, 4, 84⟩,
  ⟨759, 32, 4, 4, 40⟩,
  ⟨759, 33, 4, 4, 66⟩,
  ⟨759, 34, 4, 6, 66⟩,
  ⟨759, 36, 4, 4, 66⟩,
  ⟨759, 37, 4, 6, 84⟩,
  ⟨759, 64, 4, 4, 40⟩,
  ⟨759, 65, 4, 4, 66⟩,
  ⟨759, 66, 4, 6, 66⟩,
  ⟨759, 68, 4, 4, 66⟩,
  ⟨759, 69, 4, 6, 84⟩,
  ⟨759, 80, 4, 4, 66⟩,
  ⟨759, 81, 4, 6, 84⟩,
  ⟨759, 82, 3, 7, 83⟩,
  ⟨759, 84, 4, 6, 86⟩,
  ⟨759, 85, 4, 6, 98⟩,
  ⟨759, 128, 4, 2, 40⟩,
  ⟨759, 129, 4, 4, 66⟩,
  ⟨759, 130, 4, 4, 66⟩,
  ⟨759, 132, 4, 4, 64⟩,
  ⟨759, 133, 4, 4, 84⟩,
  ⟨759, 144, 4, 4, 64⟩,
  ⟨759, 145, 4, 4, 84⟩,
  ⟨759, 146, 3, 6, 84⟩,
  ⟨759, 148, 4, 4, 84⟩,
  ⟨759, 149, 4, 6, 98⟩,
  ⟨759, 160, 4, 4, 66⟩,
  ⟨759, 161, 4, 6, 86⟩,
  ⟨759, 162, 3, 7, 83⟩,
  ⟨759, 164, 4, 6, 84⟩,
  ⟨759, 165, 4, 6, 98⟩,
  ⟨759, 512, 4, 4, 40⟩,
  ⟨759, 513, 4, 4, 66⟩,
  ⟨759, 514, 3, 7, 65⟩,
  ⟨759, 516, 4, 4, 66⟩,
  ⟨759, 517, 3, 6, 84⟩,
  ⟨759, 528, 4, 4, 66⟩,
  ⟨759, 529, 3, 6, 84⟩,
  ⟨759, 530, 3, 7, 81⟩,
  ⟨759, 532, 4, 6, 86⟩,
  ⟨759, 533, 3, 7, 98⟩,
  ⟨759, 544, 4, 6, 66⟩,
  ⟨759, 545, 3, 7, 83⟩,
  ⟨759, 546, 3, 8, 80⟩,
  ⟨759, 548, 3, 6, 83⟩,
  ⟨759, 549, 3, 7, 94⟩,
  ⟨759, 576, 4, 6, 66⟩,
  ⟨759, 577, 3, 6, 83⟩,
  ⟨759, 578, 3, 8, 80⟩,
  ⟨759, 580, 3, 7, 83⟩,
  ⟨759, 581, 3, 7, 94⟩,
  ⟨759, 592, 3, 7, 83⟩,
  ⟨759, 593, 3, 7, 94⟩,
  ⟨759, 594, 2, 8, 92⟩,
  ⟨759, 596, 3, 8, 96⟩,
  ⟨759, 597, 3, 8, 102⟩,
  ⟨759, 640, 4, 4, 66⟩,
  ⟨759, 641, 4, 6, 86⟩,
  ⟨759, 642, 3, 7, 81⟩,
  ⟨759, 644, 3, 6, 84⟩,
  ⟨759, 645, 3, 7, 98⟩,
  ⟨759, 656, 3, 6, 84⟩,
  ⟨759, 657, 3, 6, 98⟩,
  ⟨759, 658, 2, 8, 92⟩,
  ⟨759, 660, 3, 6, 98⟩,
  ⟨759, 661, 3, 8, 106⟩,
  ⟨759, 672, 3, 7, 83⟩,
  ⟨759, 673, 3, 8, 96⟩,
  ⟨759, 674, 2, 8, 92⟩,
  ⟨759, 676, 3, 7, 94⟩,
  ⟨759, 677, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range759Keys : erdos1011PriceS10A5L9Range759Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range759Domain 759 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range759Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range759Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range759 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range759Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range759Keys erdos1011PriceS10A5L9Range759Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range759
