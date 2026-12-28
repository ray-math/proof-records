import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range958Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range958Table : List Erdos1011PriceWitness := [
  ⟨958, 2, 4, 2, 40⟩,
  ⟨958, 4, 4, 4, 40⟩,
  ⟨958, 8, 4, 4, 40⟩,
  ⟨958, 10, 4, 4, 66⟩,
  ⟨958, 16, 4, 4, 40⟩,
  ⟨958, 18, 4, 4, 66⟩,
  ⟨958, 20, 4, 6, 66⟩,
  ⟨958, 32, 4, 2, 40⟩,
  ⟨958, 34, 4, 4, 64⟩,
  ⟨958, 36, 4, 4, 66⟩,
  ⟨958, 40, 4, 4, 66⟩,
  ⟨958, 42, 4, 6, 84⟩,
  ⟨958, 128, 4, 2, 40⟩,
  ⟨958, 130, 4, 4, 64⟩,
  ⟨958, 132, 4, 4, 66⟩,
  ⟨958, 136, 4, 4, 66⟩,
  ⟨958, 138, 4, 6, 84⟩,
  ⟨958, 144, 4, 4, 66⟩,
  ⟨958, 146, 3, 6, 84⟩,
  ⟨958, 148, 3, 7, 83⟩,
  ⟨958, 160, 4, 4, 66⟩,
  ⟨958, 162, 4, 4, 84⟩,
  ⟨958, 164, 4, 6, 86⟩,
  ⟨958, 168, 4, 6, 86⟩,
  ⟨958, 170, 4, 6, 98⟩,
  ⟨958, 256, 4, 2, 40⟩,
  ⟨958, 258, 4, 4, 66⟩,
  ⟨958, 260, 4, 4, 66⟩,
  ⟨958, 264, 4, 4, 66⟩,
  ⟨958, 266, 4, 6, 86⟩,
  ⟨958, 272, 4, 4, 66⟩,
  ⟨958, 274, 4, 6, 86⟩,
  ⟨958, 276, 3, 7, 83⟩,
  ⟨958, 288, 4, 4, 64⟩,
  ⟨958, 290, 4, 4, 84⟩,
  ⟨958, 292, 3, 6, 84⟩,
  ⟨958, 296, 4, 6, 84⟩,
  ⟨958, 298, 4, 6, 98⟩,
  ⟨958, 512, 4, 4, 40⟩,
  ⟨958, 514, 4, 4, 66⟩,
  ⟨958, 516, 3, 6, 65⟩,
  ⟨958, 520, 3, 6, 66⟩,
  ⟨958, 522, 3, 6, 83⟩,
  ⟨958, 528, 3, 6, 65⟩,
  ⟨958, 530, 3, 7, 81⟩,
  ⟨958, 532, 3, 8, 80⟩,
  ⟨958, 544, 4, 4, 66⟩,
  ⟨958, 546, 3, 6, 82⟩,
  ⟨958, 548, 3, 7, 81⟩,
  ⟨958, 552, 3, 6, 83⟩,
  ⟨958, 554, 3, 7, 94⟩,
  ⟨958, 640, 4, 4, 66⟩,
  ⟨958, 642, 3, 6, 82⟩,
  ⟨958, 644, 3, 7, 81⟩,
  ⟨958, 648, 3, 6, 83⟩,
  ⟨958, 650, 3, 7, 94⟩,
  ⟨958, 656, 3, 7, 81⟩,
  ⟨958, 658, 2, 8, 92⟩,
  ⟨958, 660, 2, 8, 92⟩,
  ⟨958, 672, 3, 6, 86⟩,
  ⟨958, 674, 3, 7, 96⟩,
  ⟨958, 676, 3, 8, 94⟩,
  ⟨958, 680, 3, 8, 96⟩,
  ⟨958, 682, 3, 8, 102⟩,
  ⟨958, 768, 4, 4, 66⟩,
  ⟨958, 770, 3, 6, 86⟩,
  ⟨958, 772, 3, 7, 81⟩,
  ⟨958, 776, 3, 6, 83⟩,
  ⟨958, 778, 3, 8, 96⟩,
  ⟨958, 784, 3, 7, 81⟩,
  ⟨958, 786, 3, 8, 94⟩,
  ⟨958, 788, 2, 8, 92⟩,
  ⟨958, 800, 3, 6, 82⟩,
  ⟨958, 802, 3, 7, 96⟩,
  ⟨958, 804, 2, 8, 92⟩,
  ⟨958, 808, 3, 7, 94⟩,
  ⟨958, 810, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range958Keys : erdos1011PriceS10A5L9Range958Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range958Domain 958 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range958Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range958Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range958 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range958Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range958Keys erdos1011PriceS10A5L9Range958Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range958
