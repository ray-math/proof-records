import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range821Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range821Table : List Erdos1011PriceWitness := [
  ⟨821, 1, 6, 6, 44⟩,
  ⟨821, 4, 6, 4, 42⟩,
  ⟨821, 5, 6, 6, 68⟩,
  ⟨821, 16, 6, 6, 44⟩,
  ⟨821, 17, 6, 6, 68⟩,
  ⟨821, 20, 6, 6, 68⟩,
  ⟨821, 21, 6, 6, 84⟩,
  ⟨821, 32, 6, 6, 44⟩,
  ⟨821, 33, 6, 6, 70⟩,
  ⟨821, 36, 6, 6, 68⟩,
  ⟨821, 37, 6, 6, 84⟩,
  ⟨821, 256, 6, 6, 44⟩,
  ⟨821, 260, 6, 6, 68⟩,
  ⟨821, 272, 6, 6, 70⟩,
  ⟨821, 276, 6, 6, 84⟩,
  ⟨821, 288, 6, 8, 68⟩,
  ⟨821, 292, 6, 6, 82⟩,
  ⟨821, 512, 6, 8, 42⟩,
  ⟨821, 513, 6, 8, 68⟩,
  ⟨821, 516, 6, 6, 68⟩,
  ⟨821, 517, 6, 8, 82⟩,
  ⟨821, 528, 6, 8, 68⟩,
  ⟨821, 529, 4, 8, 80⟩,
  ⟨821, 532, 6, 8, 82⟩,
  ⟨821, 533, 4, 8, 88⟩,
  ⟨821, 544, 4, 8, 68⟩,
  ⟨821, 545, 4, 8, 78⟩,
  ⟨821, 548, 4, 8, 80⟩,
  ⟨821, 549, 4, 8, 84⟩,
  ⟨821, 768, 4, 8, 68⟩,
  ⟨821, 772, 4, 8, 80⟩,
  ⟨821, 784, 4, 8, 78⟩,
  ⟨821, 788, 4, 8, 84⟩,
  ⟨821, 800, 4, 8, 74⟩,
  ⟨821, 804, 4, 8, 78⟩,
  ⟨822, 2, 6, 6, 42⟩,
  ⟨822, 4, 6, 6, 42⟩,
  ⟨822, 16, 6, 6, 42⟩,
  ⟨822, 18, 6, 6, 66⟩,
  ⟨822, 20, 6, 6, 70⟩,
  ⟨822, 32, 6, 6, 42⟩,
  ⟨822, 34, 6, 6, 68⟩,
  ⟨822, 36, 6, 6, 68⟩,
  ⟨822, 256, 6, 4, 42⟩,
  ⟨822, 258, 6, 6, 68⟩,
  ⟨822, 260, 6, 6, 66⟩,
  ⟨822, 272, 6, 6, 66⟩,
  ⟨822, 274, 6, 6, 82⟩,
  ⟨822, 276, 6, 6, 84⟩,
  ⟨822, 288, 6, 6, 66⟩,
  ⟨822, 290, 6, 8, 82⟩,
  ⟨822, 292, 6, 6, 80⟩,
  ⟨822, 512, 6, 8, 40⟩,
  ⟨822, 514, 6, 8, 66⟩,
  ⟨822, 516, 6, 8, 66⟩,
  ⟨822, 528, 6, 8, 66⟩,
  ⟨822, 530, 4, 8, 76⟩,
  ⟨822, 532, 4, 8, 80⟩,
  ⟨822, 544, 4, 8, 64⟩,
  ⟨822, 546, 4, 8, 74⟩,
  ⟨822, 548, 4, 8, 74⟩,
  ⟨822, 768, 6, 8, 66⟩,
  ⟨822, 770, 4, 8, 80⟩,
  ⟨822, 772, 4, 8, 78⟩,
  ⟨822, 784, 4, 8, 78⟩,
  ⟨822, 786, 4, 8, 82⟩,
  ⟨822, 788, 4, 8, 84⟩,
  ⟨822, 800, 4, 8, 74⟩,
  ⟨822, 802, 4, 8, 80⟩,
  ⟨822, 804, 4, 8, 76⟩]

theorem erdos1011PriceS10A5L9Range821Keys : erdos1011PriceS10A5L9Range821Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range821Domain 821 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range821Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range821Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range821 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 823) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range821Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range821Keys erdos1011PriceS10A5L9Range821Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range821
