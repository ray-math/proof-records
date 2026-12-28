import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range917Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range917Table : List Erdos1011PriceWitness := [
  ⟨917, 1, 6, 6, 46⟩,
  ⟨917, 4, 6, 4, 44⟩,
  ⟨917, 5, 6, 6, 70⟩,
  ⟨917, 16, 6, 4, 46⟩,
  ⟨917, 17, 6, 6, 70⟩,
  ⟨917, 20, 6, 4, 70⟩,
  ⟨917, 21, 6, 6, 84⟩,
  ⟨917, 128, 6, 6, 46⟩,
  ⟨917, 129, 6, 6, 72⟩,
  ⟨917, 132, 6, 6, 70⟩,
  ⟨917, 133, 6, 6, 86⟩,
  ⟨917, 144, 6, 6, 70⟩,
  ⟨917, 145, 6, 6, 84⟩,
  ⟨917, 148, 6, 6, 82⟩,
  ⟨917, 149, 6, 8, 88⟩,
  ⟨917, 256, 6, 8, 44⟩,
  ⟨917, 260, 6, 6, 70⟩,
  ⟨917, 272, 6, 8, 70⟩,
  ⟨917, 276, 6, 8, 84⟩,
  ⟨917, 512, 6, 8, 44⟩,
  ⟨917, 513, 6, 8, 70⟩,
  ⟨917, 516, 6, 6, 70⟩,
  ⟨917, 517, 6, 8, 84⟩,
  ⟨917, 528, 6, 8, 70⟩,
  ⟨917, 529, 6, 8, 84⟩,
  ⟨917, 532, 6, 8, 84⟩,
  ⟨917, 533, 6, 8, 88⟩,
  ⟨917, 640, 6, 8, 70⟩,
  ⟨917, 641, 4, 8, 84⟩,
  ⟨917, 644, 6, 8, 84⟩,
  ⟨917, 645, 4, 8, 90⟩,
  ⟨917, 656, 4, 8, 84⟩,
  ⟨917, 657, 4, 8, 86⟩,
  ⟨917, 660, 6, 8, 86⟩,
  ⟨917, 661, 6, 8, 84⟩,
  ⟨917, 768, 4, 8, 68⟩,
  ⟨917, 772, 4, 8, 80⟩,
  ⟨917, 784, 4, 8, 80⟩,
  ⟨917, 788, 4, 8, 86⟩,
  ⟨918, 2, 6, 6, 42⟩,
  ⟨918, 4, 6, 6, 42⟩,
  ⟨918, 16, 6, 4, 42⟩,
  ⟨918, 18, 6, 6, 66⟩,
  ⟨918, 20, 6, 6, 68⟩,
  ⟨918, 128, 6, 6, 42⟩,
  ⟨918, 130, 6, 6, 68⟩,
  ⟨918, 132, 6, 6, 68⟩,
  ⟨918, 144, 6, 6, 66⟩,
  ⟨918, 146, 6, 6, 80⟩,
  ⟨918, 148, 6, 8, 82⟩,
  ⟨918, 256, 6, 6, 42⟩,
  ⟨918, 258, 6, 6, 70⟩,
  ⟨918, 260, 6, 6, 66⟩,
  ⟨918, 272, 6, 6, 66⟩,
  ⟨918, 274, 6, 6, 84⟩,
  ⟨918, 276, 6, 6, 82⟩,
  ⟨918, 512, 6, 8, 40⟩,
  ⟨918, 514, 6, 8, 66⟩,
  ⟨918, 516, 6, 8, 66⟩,
  ⟨918, 528, 6, 8, 66⟩,
  ⟨918, 530, 4, 8, 78⟩,
  ⟨918, 532, 4, 8, 80⟩,
  ⟨918, 640, 4, 8, 64⟩,
  ⟨918, 642, 4, 8, 74⟩,
  ⟨918, 644, 4, 8, 74⟩,
  ⟨918, 656, 4, 8, 74⟩,
  ⟨918, 658, 4, 8, 76⟩,
  ⟨918, 660, 4, 8, 80⟩,
  ⟨918, 768, 6, 8, 66⟩,
  ⟨918, 770, 4, 8, 80⟩,
  ⟨918, 772, 4, 8, 76⟩,
  ⟨918, 784, 4, 8, 78⟩,
  ⟨918, 786, 4, 8, 84⟩,
  ⟨918, 788, 4, 8, 82⟩]

theorem erdos1011PriceS10A5L9Range917Keys : erdos1011PriceS10A5L9Range917Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range917Domain 917 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range917Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range917Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range917 {R J : Nat}
    (hR : 917 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range917Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range917Keys erdos1011PriceS10A5L9Range917Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range917
