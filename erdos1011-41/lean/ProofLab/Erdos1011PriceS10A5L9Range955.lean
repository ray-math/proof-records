import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range955Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range955Table : List Erdos1011PriceWitness := [
  ⟨955, 1, 4, 4, 40⟩,
  ⟨955, 2, 4, 2, 40⟩,
  ⟨955, 8, 4, 2, 40⟩,
  ⟨955, 9, 4, 4, 66⟩,
  ⟨955, 10, 4, 4, 66⟩,
  ⟨955, 16, 4, 4, 40⟩,
  ⟨955, 17, 4, 6, 66⟩,
  ⟨955, 18, 4, 4, 66⟩,
  ⟨955, 32, 4, 2, 40⟩,
  ⟨955, 33, 4, 4, 66⟩,
  ⟨955, 34, 4, 4, 64⟩,
  ⟨955, 40, 4, 4, 64⟩,
  ⟨955, 41, 4, 6, 84⟩,
  ⟨955, 42, 4, 4, 84⟩,
  ⟨955, 128, 4, 2, 40⟩,
  ⟨955, 129, 4, 4, 66⟩,
  ⟨955, 130, 4, 4, 64⟩,
  ⟨955, 136, 4, 4, 64⟩,
  ⟨955, 137, 4, 6, 84⟩,
  ⟨955, 138, 4, 4, 84⟩,
  ⟨955, 144, 4, 4, 66⟩,
  ⟨955, 145, 3, 7, 83⟩,
  ⟨955, 146, 3, 6, 84⟩,
  ⟨955, 160, 4, 4, 66⟩,
  ⟨955, 161, 4, 6, 86⟩,
  ⟨955, 162, 4, 4, 84⟩,
  ⟨955, 168, 4, 4, 84⟩,
  ⟨955, 169, 4, 6, 98⟩,
  ⟨955, 170, 4, 6, 98⟩,
  ⟨955, 256, 4, 4, 40⟩,
  ⟨955, 258, 4, 4, 66⟩,
  ⟨955, 264, 4, 4, 66⟩,
  ⟨955, 266, 4, 6, 86⟩,
  ⟨955, 272, 4, 6, 66⟩,
  ⟨955, 274, 3, 7, 83⟩,
  ⟨955, 288, 4, 4, 66⟩,
  ⟨955, 290, 4, 6, 84⟩,
  ⟨955, 296, 4, 6, 84⟩,
  ⟨955, 298, 4, 6, 98⟩,
  ⟨955, 512, 4, 4, 40⟩,
  ⟨955, 513, 4, 6, 66⟩,
  ⟨955, 514, 4, 4, 66⟩,
  ⟨955, 520, 4, 4, 66⟩,
  ⟨955, 521, 3, 6, 83⟩,
  ⟨955, 522, 4, 6, 86⟩,
  ⟨955, 528, 3, 7, 65⟩,
  ⟨955, 529, 3, 8, 80⟩,
  ⟨955, 530, 3, 7, 81⟩,
  ⟨955, 544, 4, 4, 66⟩,
  ⟨955, 545, 3, 7, 83⟩,
  ⟨955, 546, 3, 6, 84⟩,
  ⟨955, 552, 3, 6, 84⟩,
  ⟨955, 553, 3, 7, 94⟩,
  ⟨955, 554, 3, 7, 98⟩,
  ⟨955, 640, 4, 4, 66⟩,
  ⟨955, 641, 3, 7, 83⟩,
  ⟨955, 642, 3, 6, 84⟩,
  ⟨955, 648, 3, 6, 84⟩,
  ⟨955, 649, 3, 7, 94⟩,
  ⟨955, 650, 3, 6, 98⟩,
  ⟨955, 656, 3, 7, 81⟩,
  ⟨955, 657, 2, 8, 92⟩,
  ⟨955, 658, 2, 8, 92⟩,
  ⟨955, 672, 4, 6, 86⟩,
  ⟨955, 673, 3, 8, 96⟩,
  ⟨955, 674, 3, 6, 98⟩,
  ⟨955, 680, 3, 7, 98⟩,
  ⟨955, 681, 3, 8, 102⟩,
  ⟨955, 682, 3, 8, 106⟩,
  ⟨955, 768, 4, 6, 66⟩,
  ⟨955, 770, 3, 7, 83⟩,
  ⟨955, 776, 3, 7, 83⟩,
  ⟨955, 778, 3, 8, 96⟩,
  ⟨955, 784, 3, 8, 80⟩,
  ⟨955, 786, 2, 8, 92⟩,
  ⟨955, 800, 3, 6, 83⟩,
  ⟨955, 802, 3, 7, 94⟩,
  ⟨955, 808, 3, 7, 94⟩,
  ⟨955, 810, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range955Keys : erdos1011PriceS10A5L9Range955Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range955Domain 955 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range955Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range955Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range955 {R J : Nat}
    (hR : 955 ≤ R ∧ R < 956) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range955Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range955Keys erdos1011PriceS10A5L9Range955Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range955
