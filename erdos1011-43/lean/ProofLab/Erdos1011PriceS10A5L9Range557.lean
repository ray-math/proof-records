import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range557Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range557Table : List Erdos1011PriceWitness := [
  ⟨557, 1, 8, 6, 40⟩,
  ⟨557, 4, 8, 6, 42⟩,
  ⟨557, 5, 8, 8, 66⟩,
  ⟨557, 8, 8, 6, 42⟩,
  ⟨557, 9, 8, 6, 64⟩,
  ⟨557, 32, 8, 6, 40⟩,
  ⟨557, 33, 8, 6, 62⟩,
  ⟨557, 36, 8, 6, 64⟩,
  ⟨557, 37, 8, 8, 74⟩,
  ⟨557, 40, 8, 8, 66⟩,
  ⟨557, 41, 8, 8, 74⟩,
  ⟨557, 512, 6, 8, 38⟩,
  ⟨557, 513, 6, 8, 58⟩,
  ⟨557, 516, 6, 8, 58⟩,
  ⟨557, 517, 6, 10, 68⟩,
  ⟨557, 520, 6, 8, 58⟩,
  ⟨557, 521, 6, 8, 66⟩,
  ⟨557, 544, 6, 8, 58⟩,
  ⟨557, 545, 6, 8, 66⟩,
  ⟨557, 548, 6, 8, 66⟩,
  ⟨557, 549, 6, 10, 66⟩,
  ⟨557, 552, 6, 10, 68⟩,
  ⟨557, 553, 6, 10, 66⟩,
  ⟨558, 2, 8, 6, 40⟩,
  ⟨558, 4, 6, 8, 40⟩,
  ⟨558, 8, 8, 6, 38⟩,
  ⟨558, 10, 6, 6, 64⟩,
  ⟨558, 32, 8, 4, 38⟩,
  ⟨558, 34, 6, 6, 62⟩,
  ⟨558, 36, 6, 8, 60⟩,
  ⟨558, 40, 8, 6, 62⟩,
  ⟨558, 42, 6, 8, 72⟩,
  ⟨558, 512, 6, 8, 40⟩,
  ⟨558, 514, 6, 8, 60⟩,
  ⟨558, 516, 6, 10, 58⟩,
  ⟨558, 520, 6, 8, 60⟩,
  ⟨558, 522, 6, 8, 70⟩,
  ⟨558, 544, 6, 8, 60⟩,
  ⟨558, 546, 6, 8, 68⟩,
  ⟨558, 548, 6, 10, 68⟩,
  ⟨558, 552, 6, 8, 70⟩,
  ⟨558, 554, 6, 10, 70⟩,
  ⟨559, 1, 6, 6, 42⟩,
  ⟨559, 2, 6, 6, 42⟩,
  ⟨559, 4, 6, 6, 42⟩,
  ⟨559, 5, 6, 8, 68⟩,
  ⟨559, 8, 6, 4, 42⟩,
  ⟨559, 9, 6, 6, 66⟩,
  ⟨559, 10, 6, 6, 68⟩,
  ⟨559, 32, 6, 4, 40⟩,
  ⟨559, 33, 6, 6, 66⟩,
  ⟨559, 34, 6, 6, 66⟩,
  ⟨559, 36, 6, 6, 66⟩,
  ⟨559, 37, 6, 8, 82⟩,
  ⟨559, 40, 6, 6, 66⟩,
  ⟨559, 41, 6, 6, 80⟩,
  ⟨559, 42, 6, 8, 82⟩,
  ⟨559, 512, 6, 6, 42⟩,
  ⟨559, 513, 6, 8, 68⟩,
  ⟨559, 514, 4, 8, 68⟩,
  ⟨559, 516, 4, 8, 68⟩,
  ⟨559, 517, 4, 8, 80⟩,
  ⟨559, 520, 6, 6, 68⟩,
  ⟨559, 521, 6, 8, 82⟩,
  ⟨559, 522, 4, 8, 80⟩,
  ⟨559, 544, 6, 6, 66⟩,
  ⟨559, 545, 6, 8, 82⟩,
  ⟨559, 546, 4, 8, 80⟩,
  ⟨559, 548, 4, 8, 80⟩,
  ⟨559, 549, 4, 8, 86⟩,
  ⟨559, 552, 6, 8, 82⟩,
  ⟨559, 553, 6, 8, 86⟩,
  ⟨559, 554, 4, 8, 88⟩,
  ⟨560, 16, 8, 8, 26⟩,
  ⟨560, 32, 8, 8, 26⟩,
  ⟨560, 512, 8, 8, 26⟩,
  ⟨560, 528, 8, 10, 36⟩,
  ⟨560, 544, 8, 10, 36⟩]

theorem erdos1011PriceS10A5L9Range557Keys : erdos1011PriceS10A5L9Range557Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range557Domain 557 4 := by decide +kernel

theorem erdos1011PriceS10A5L9Range557Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range557Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range557 {R J : Nat}
    (hR : 557 ≤ R ∧ R < 561) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range557Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range557Keys erdos1011PriceS10A5L9Range557Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range557
