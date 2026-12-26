import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range951Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range951Table : List Erdos1011PriceWitness := [
  ⟨951, 1, 4, 4, 40⟩,
  ⟨951, 2, 4, 4, 40⟩,
  ⟨951, 4, 4, 2, 40⟩,
  ⟨951, 5, 4, 4, 66⟩,
  ⟨951, 16, 4, 2, 40⟩,
  ⟨951, 17, 4, 4, 66⟩,
  ⟨951, 18, 4, 4, 66⟩,
  ⟨951, 20, 4, 4, 66⟩,
  ⟨951, 21, 4, 6, 86⟩,
  ⟨951, 32, 4, 2, 40⟩,
  ⟨951, 33, 4, 4, 66⟩,
  ⟨951, 34, 4, 4, 66⟩,
  ⟨951, 36, 4, 4, 64⟩,
  ⟨951, 37, 4, 6, 84⟩,
  ⟨951, 128, 4, 2, 40⟩,
  ⟨951, 129, 4, 4, 66⟩,
  ⟨951, 130, 4, 4, 66⟩,
  ⟨951, 132, 4, 4, 64⟩,
  ⟨951, 133, 4, 6, 84⟩,
  ⟨951, 144, 4, 4, 64⟩,
  ⟨951, 145, 4, 6, 84⟩,
  ⟨951, 146, 3, 6, 84⟩,
  ⟨951, 148, 4, 4, 84⟩,
  ⟨951, 149, 4, 6, 98⟩,
  ⟨951, 160, 4, 4, 66⟩,
  ⟨951, 161, 4, 6, 86⟩,
  ⟨951, 162, 4, 6, 86⟩,
  ⟨951, 164, 4, 4, 84⟩,
  ⟨951, 165, 4, 6, 98⟩,
  ⟨951, 256, 4, 4, 40⟩,
  ⟨951, 258, 4, 6, 66⟩,
  ⟨951, 260, 4, 4, 66⟩,
  ⟨951, 272, 4, 4, 66⟩,
  ⟨951, 274, 3, 7, 83⟩,
  ⟨951, 276, 4, 6, 86⟩,
  ⟨951, 288, 4, 4, 66⟩,
  ⟨951, 290, 3, 7, 83⟩,
  ⟨951, 292, 3, 6, 84⟩,
  ⟨951, 512, 4, 4, 40⟩,
  ⟨951, 513, 3, 6, 66⟩,
  ⟨951, 514, 3, 6, 65⟩,
  ⟨951, 516, 4, 4, 66⟩,
  ⟨951, 517, 3, 6, 83⟩,
  ⟨951, 528, 4, 4, 66⟩,
  ⟨951, 529, 3, 6, 83⟩,
  ⟨951, 530, 3, 7, 81⟩,
  ⟨951, 532, 3, 6, 86⟩,
  ⟨951, 533, 3, 8, 96⟩,
  ⟨951, 544, 4, 4, 66⟩,
  ⟨951, 545, 3, 6, 83⟩,
  ⟨951, 546, 3, 7, 81⟩,
  ⟨951, 548, 3, 6, 82⟩,
  ⟨951, 549, 3, 7, 94⟩,
  ⟨951, 640, 4, 4, 66⟩,
  ⟨951, 641, 3, 6, 83⟩,
  ⟨951, 642, 3, 7, 81⟩,
  ⟨951, 644, 3, 6, 82⟩,
  ⟨951, 645, 3, 7, 94⟩,
  ⟨951, 656, 3, 6, 82⟩,
  ⟨951, 657, 3, 7, 94⟩,
  ⟨951, 658, 2, 8, 92⟩,
  ⟨951, 660, 3, 7, 96⟩,
  ⟨951, 661, 3, 8, 102⟩,
  ⟨951, 672, 3, 6, 86⟩,
  ⟨951, 673, 3, 8, 96⟩,
  ⟨951, 674, 3, 8, 94⟩,
  ⟨951, 676, 3, 7, 96⟩,
  ⟨951, 677, 3, 8, 102⟩,
  ⟨951, 768, 3, 6, 65⟩,
  ⟨951, 770, 3, 8, 80⟩,
  ⟨951, 772, 3, 7, 81⟩,
  ⟨951, 784, 3, 7, 81⟩,
  ⟨951, 786, 2, 8, 92⟩,
  ⟨951, 788, 3, 8, 94⟩,
  ⟨951, 800, 3, 7, 81⟩,
  ⟨951, 802, 2, 8, 92⟩,
  ⟨951, 804, 2, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range951Keys : erdos1011PriceS10A5L9Range951Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range951Domain 951 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range951Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range951Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range951 {R J : Nat}
    (hR : 951 ≤ R ∧ R < 952) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range951Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range951Keys erdos1011PriceS10A5L9Range951Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range951
