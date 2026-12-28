import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range691Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range691Table : List Erdos1011PriceWitness := [
  ⟨691, 1, 6, 6, 44⟩,
  ⟨691, 2, 6, 6, 44⟩,
  ⟨691, 16, 6, 6, 44⟩,
  ⟨691, 17, 6, 6, 70⟩,
  ⟨691, 18, 6, 8, 68⟩,
  ⟨691, 32, 6, 6, 44⟩,
  ⟨691, 33, 6, 6, 68⟩,
  ⟨691, 34, 6, 6, 70⟩,
  ⟨691, 128, 6, 4, 42⟩,
  ⟨691, 129, 6, 6, 68⟩,
  ⟨691, 130, 6, 6, 68⟩,
  ⟨691, 144, 6, 6, 68⟩,
  ⟨691, 145, 6, 6, 84⟩,
  ⟨691, 146, 6, 6, 82⟩,
  ⟨691, 160, 6, 6, 68⟩,
  ⟨691, 161, 6, 6, 84⟩,
  ⟨691, 162, 6, 6, 84⟩,
  ⟨691, 512, 6, 8, 42⟩,
  ⟨691, 513, 6, 8, 68⟩,
  ⟨691, 514, 4, 8, 68⟩,
  ⟨691, 528, 4, 8, 68⟩,
  ⟨691, 529, 4, 8, 78⟩,
  ⟨691, 530, 4, 8, 74⟩,
  ⟨691, 544, 6, 8, 68⟩,
  ⟨691, 545, 4, 8, 80⟩,
  ⟨691, 546, 4, 8, 78⟩,
  ⟨691, 640, 6, 6, 68⟩,
  ⟨691, 641, 6, 8, 82⟩,
  ⟨691, 642, 4, 8, 80⟩,
  ⟨691, 656, 4, 8, 80⟩,
  ⟨691, 657, 4, 8, 84⟩,
  ⟨691, 658, 4, 8, 78⟩,
  ⟨691, 672, 6, 8, 82⟩,
  ⟨691, 673, 4, 8, 88⟩,
  ⟨691, 674, 4, 8, 84⟩,
  ⟨692, 4, 8, 6, 40⟩,
  ⟨692, 16, 8, 6, 42⟩,
  ⟨692, 20, 8, 8, 66⟩,
  ⟨692, 32, 8, 6, 42⟩,
  ⟨692, 36, 8, 6, 64⟩,
  ⟨692, 128, 8, 6, 40⟩,
  ⟨692, 132, 8, 6, 62⟩,
  ⟨692, 144, 8, 6, 64⟩,
  ⟨692, 148, 8, 8, 74⟩,
  ⟨692, 160, 8, 8, 66⟩,
  ⟨692, 164, 8, 8, 74⟩,
  ⟨692, 512, 6, 8, 38⟩,
  ⟨692, 516, 6, 8, 58⟩,
  ⟨692, 528, 6, 8, 58⟩,
  ⟨692, 532, 6, 10, 68⟩,
  ⟨692, 544, 6, 8, 58⟩,
  ⟨692, 548, 6, 8, 66⟩,
  ⟨692, 640, 6, 8, 58⟩,
  ⟨692, 644, 6, 8, 66⟩,
  ⟨692, 656, 6, 8, 66⟩,
  ⟨692, 660, 6, 10, 66⟩,
  ⟨692, 672, 6, 10, 68⟩,
  ⟨692, 676, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range691Keys : erdos1011PriceS10A5L9Range691Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range691Domain 691 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range691Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range691Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range691 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range691Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range691Keys erdos1011PriceS10A5L9Range691Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range691
