import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range677Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range677Table : List Erdos1011PriceWitness := [
  ⟨677, 1, 8, 6, 42⟩,
  ⟨677, 4, 8, 6, 44⟩,
  ⟨677, 5, 8, 6, 68⟩,
  ⟨677, 32, 8, 6, 44⟩,
  ⟨677, 33, 8, 6, 66⟩,
  ⟨677, 36, 8, 6, 68⟩,
  ⟨677, 37, 8, 6, 76⟩,
  ⟨677, 128, 8, 6, 42⟩,
  ⟨677, 129, 8, 6, 64⟩,
  ⟨677, 132, 8, 6, 66⟩,
  ⟨677, 133, 8, 6, 76⟩,
  ⟨677, 160, 8, 6, 68⟩,
  ⟨677, 161, 8, 6, 76⟩,
  ⟨677, 164, 8, 6, 76⟩,
  ⟨677, 165, 8, 8, 68⟩,
  ⟨677, 512, 6, 10, 38⟩,
  ⟨677, 513, 6, 8, 60⟩,
  ⟨677, 516, 6, 10, 58⟩,
  ⟨677, 517, 4, 10, 68⟩,
  ⟨677, 544, 6, 10, 58⟩,
  ⟨677, 545, 4, 8, 68⟩,
  ⟨677, 548, 4, 10, 62⟩,
  ⟨677, 549, 4, 10, 60⟩,
  ⟨677, 640, 6, 8, 60⟩,
  ⟨677, 641, 6, 8, 68⟩,
  ⟨677, 644, 4, 8, 68⟩,
  ⟨677, 645, 4, 10, 66⟩,
  ⟨677, 672, 4, 10, 68⟩,
  ⟨677, 673, 4, 10, 66⟩,
  ⟨677, 676, 4, 10, 60⟩,
  ⟨677, 677, 0, 10, 50⟩,
  ⟨678, 2, 8, 8, 40⟩,
  ⟨678, 4, 8, 8, 40⟩,
  ⟨678, 32, 8, 6, 38⟩,
  ⟨678, 34, 6, 8, 64⟩,
  ⟨678, 36, 6, 6, 64⟩,
  ⟨678, 128, 8, 6, 38⟩,
  ⟨678, 130, 6, 6, 64⟩,
  ⟨678, 132, 6, 8, 64⟩,
  ⟨678, 160, 8, 6, 62⟩,
  ⟨678, 162, 6, 8, 72⟩,
  ⟨678, 164, 6, 8, 72⟩,
  ⟨678, 512, 6, 8, 40⟩,
  ⟨678, 514, 6, 8, 60⟩,
  ⟨678, 516, 6, 8, 60⟩,
  ⟨678, 544, 6, 8, 60⟩,
  ⟨678, 546, 6, 8, 70⟩,
  ⟨678, 548, 6, 8, 68⟩,
  ⟨678, 640, 6, 8, 60⟩,
  ⟨678, 642, 6, 8, 68⟩,
  ⟨678, 644, 6, 8, 70⟩,
  ⟨678, 672, 6, 8, 70⟩,
  ⟨678, 674, 6, 10, 68⟩,
  ⟨678, 676, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range677Keys : erdos1011PriceS10A5L9Range677Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range677Domain 677 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range677Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range677Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range677 {R J : Nat}
    (hR : 677 ≤ R ∧ R < 679) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range677Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range677Keys erdos1011PriceS10A5L9Range677Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range677
