import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range695Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range695Table : List Erdos1011PriceWitness := [
  ⟨695, 1, 6, 4, 46⟩,
  ⟨695, 2, 6, 6, 46⟩,
  ⟨695, 4, 6, 4, 46⟩,
  ⟨695, 5, 5, 6, 76⟩,
  ⟨695, 16, 6, 4, 46⟩,
  ⟨695, 17, 5, 6, 76⟩,
  ⟨695, 18, 4, 6, 72⟩,
  ⟨695, 20, 5, 6, 78⟩,
  ⟨695, 21, 4, 6, 94⟩,
  ⟨695, 32, 6, 4, 46⟩,
  ⟨695, 33, 5, 6, 76⟩,
  ⟨695, 34, 4, 6, 72⟩,
  ⟨695, 36, 5, 6, 76⟩,
  ⟨695, 37, 4, 6, 90⟩,
  ⟨695, 128, 6, 2, 44⟩,
  ⟨695, 129, 6, 4, 76⟩,
  ⟨695, 130, 4, 6, 72⟩,
  ⟨695, 132, 6, 4, 74⟩,
  ⟨695, 133, 4, 6, 92⟩,
  ⟨695, 144, 6, 4, 74⟩,
  ⟨695, 145, 4, 6, 92⟩,
  ⟨695, 146, 4, 6, 86⟩,
  ⟨695, 148, 4, 6, 94⟩,
  ⟨695, 149, 4, 6, 102⟩,
  ⟨695, 160, 6, 4, 76⟩,
  ⟨695, 161, 4, 6, 94⟩,
  ⟨695, 162, 4, 6, 88⟩,
  ⟨695, 164, 4, 6, 92⟩,
  ⟨695, 165, 4, 6, 100⟩,
  ⟨695, 512, 6, 6, 46⟩,
  ⟨695, 513, 4, 6, 72⟩,
  ⟨695, 514, 4, 8, 66⟩,
  ⟨695, 516, 4, 6, 72⟩,
  ⟨695, 517, 4, 8, 86⟩,
  ⟨695, 528, 4, 6, 72⟩,
  ⟨695, 529, 4, 8, 86⟩,
  ⟨695, 530, 3, 8, 80⟩,
  ⟨695, 532, 4, 8, 88⟩,
  ⟨695, 533, 4, 8, 96⟩,
  ⟨695, 544, 4, 6, 72⟩,
  ⟨695, 545, 4, 8, 86⟩,
  ⟨695, 546, 3, 8, 82⟩,
  ⟨695, 548, 4, 8, 86⟩,
  ⟨695, 549, 4, 8, 92⟩,
  ⟨695, 640, 4, 6, 72⟩,
  ⟨695, 641, 4, 6, 88⟩,
  ⟨695, 642, 4, 8, 82⟩,
  ⟨695, 644, 4, 6, 86⟩,
  ⟨695, 645, 4, 8, 94⟩,
  ⟨695, 656, 4, 6, 86⟩,
  ⟨695, 657, 4, 8, 94⟩,
  ⟨695, 658, 3, 8, 87⟩,
  ⟨695, 660, 4, 8, 96⟩,
  ⟨695, 661, 4, 8, 98⟩,
  ⟨695, 672, 4, 6, 88⟩,
  ⟨695, 673, 4, 8, 96⟩,
  ⟨695, 674, 3, 8, 91⟩,
  ⟨695, 676, 4, 8, 94⟩,
  ⟨695, 677, 4, 8, 96⟩,
  ⟨696, 8, 8, 6, 40⟩,
  ⟨696, 16, 6, 8, 40⟩,
  ⟨696, 32, 8, 6, 38⟩,
  ⟨696, 40, 6, 6, 64⟩,
  ⟨696, 128, 8, 4, 38⟩,
  ⟨696, 136, 6, 6, 62⟩,
  ⟨696, 144, 6, 8, 60⟩,
  ⟨696, 160, 8, 6, 62⟩,
  ⟨696, 168, 6, 8, 72⟩,
  ⟨696, 512, 6, 8, 40⟩,
  ⟨696, 520, 6, 8, 60⟩,
  ⟨696, 528, 6, 10, 58⟩,
  ⟨696, 544, 6, 8, 60⟩,
  ⟨696, 552, 6, 8, 70⟩,
  ⟨696, 640, 6, 8, 60⟩,
  ⟨696, 648, 6, 8, 68⟩,
  ⟨696, 656, 6, 10, 68⟩,
  ⟨696, 672, 6, 8, 70⟩,
  ⟨696, 680, 6, 10, 70⟩]

theorem erdos1011PriceS10A5L9Range695Keys : erdos1011PriceS10A5L9Range695Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range695Domain 695 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range695Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range695Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range695 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 697) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range695Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range695Keys erdos1011PriceS10A5L9Range695Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range695
