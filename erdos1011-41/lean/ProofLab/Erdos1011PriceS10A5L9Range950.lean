import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range950Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range950Table : List Erdos1011PriceWitness := [
  ⟨950, 2, 6, 4, 44⟩,
  ⟨950, 4, 6, 4, 44⟩,
  ⟨950, 16, 6, 4, 44⟩,
  ⟨950, 18, 4, 6, 70⟩,
  ⟨950, 20, 4, 6, 72⟩,
  ⟨950, 32, 6, 4, 44⟩,
  ⟨950, 34, 4, 6, 70⟩,
  ⟨950, 36, 4, 6, 70⟩,
  ⟨950, 128, 6, 4, 44⟩,
  ⟨950, 130, 4, 6, 70⟩,
  ⟨950, 132, 4, 6, 70⟩,
  ⟨950, 144, 4, 6, 70⟩,
  ⟨950, 146, 4, 6, 82⟩,
  ⟨950, 148, 4, 6, 86⟩,
  ⟨950, 160, 4, 6, 72⟩,
  ⟨950, 162, 4, 6, 86⟩,
  ⟨950, 164, 4, 6, 86⟩,
  ⟨950, 256, 6, 4, 44⟩,
  ⟨950, 258, 4, 6, 72⟩,
  ⟨950, 260, 4, 6, 70⟩,
  ⟨950, 272, 4, 6, 70⟩,
  ⟨950, 274, 4, 6, 86⟩,
  ⟨950, 276, 4, 6, 86⟩,
  ⟨950, 288, 4, 6, 70⟩,
  ⟨950, 290, 4, 6, 86⟩,
  ⟨950, 292, 4, 6, 82⟩,
  ⟨950, 512, 4, 6, 44⟩,
  ⟨950, 514, 4, 6, 66⟩,
  ⟨950, 516, 4, 6, 66⟩,
  ⟨950, 528, 4, 6, 66⟩,
  ⟨950, 530, 4, 8, 80⟩,
  ⟨950, 532, 4, 8, 82⟩,
  ⟨950, 544, 4, 6, 66⟩,
  ⟨950, 546, 4, 8, 80⟩,
  ⟨950, 548, 4, 8, 80⟩,
  ⟨950, 640, 4, 6, 66⟩,
  ⟨950, 642, 4, 8, 80⟩,
  ⟨950, 644, 4, 8, 80⟩,
  ⟨950, 656, 4, 8, 80⟩,
  ⟨950, 658, 3, 8, 83⟩,
  ⟨950, 660, 3, 8, 89⟩,
  ⟨950, 672, 4, 8, 82⟩,
  ⟨950, 674, 3, 8, 89⟩,
  ⟨950, 676, 3, 8, 89⟩,
  ⟨950, 768, 4, 6, 66⟩,
  ⟨950, 770, 4, 8, 82⟩,
  ⟨950, 772, 4, 8, 80⟩,
  ⟨950, 784, 4, 8, 80⟩,
  ⟨950, 786, 3, 8, 89⟩,
  ⟨950, 788, 3, 8, 89⟩,
  ⟨950, 800, 4, 8, 80⟩,
  ⟨950, 802, 3, 8, 89⟩,
  ⟨950, 804, 3, 8, 83⟩]

theorem erdos1011PriceS10A5L9Range950Keys : erdos1011PriceS10A5L9Range950Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range950Domain 950 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range950Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range950Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range950 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range950Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range950Keys erdos1011PriceS10A5L9Range950Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range950
