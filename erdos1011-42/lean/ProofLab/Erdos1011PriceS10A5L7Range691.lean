import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range691Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range691Table : List Erdos1011PriceWitness := [
  ⟨691, 1, 8, 6, 46⟩,
  ⟨691, 2, 6, 6, 48⟩,
  ⟨691, 16, 6, 6, 48⟩,
  ⟨691, 17, 6, 6, 74⟩,
  ⟨691, 18, 6, 8, 72⟩,
  ⟨691, 32, 8, 6, 46⟩,
  ⟨691, 33, 6, 6, 76⟩,
  ⟨691, 34, 6, 6, 74⟩,
  ⟨691, 128, 6, 8, 46⟩,
  ⟨691, 129, 6, 8, 72⟩,
  ⟨691, 130, 6, 8, 72⟩,
  ⟨691, 144, 6, 8, 72⟩,
  ⟨691, 145, 6, 8, 88⟩,
  ⟨691, 146, 6, 8, 88⟩,
  ⟨691, 160, 6, 8, 72⟩,
  ⟨691, 161, 6, 8, 90⟩,
  ⟨691, 162, 6, 8, 88⟩,
  ⟨691, 512, 6, 8, 46⟩,
  ⟨691, 513, 6, 8, 72⟩,
  ⟨691, 514, 6, 8, 72⟩,
  ⟨691, 528, 6, 8, 72⟩,
  ⟨691, 529, 6, 8, 88⟩,
  ⟨691, 530, 6, 8, 88⟩,
  ⟨691, 544, 6, 8, 72⟩,
  ⟨691, 545, 6, 8, 90⟩,
  ⟨691, 546, 6, 8, 88⟩,
  ⟨691, 640, 6, 8, 72⟩,
  ⟨691, 641, 6, 10, 88⟩,
  ⟨691, 642, 4, 10, 84⟩,
  ⟨691, 656, 4, 10, 84⟩,
  ⟨691, 657, 4, 10, 86⟩,
  ⟨691, 658, 4, 10, 80⟩,
  ⟨691, 672, 6, 10, 88⟩,
  ⟨691, 673, 4, 10, 92⟩,
  ⟨691, 674, 4, 10, 86⟩,
  ⟨692, 4, 8, 6, 42⟩,
  ⟨692, 16, 8, 6, 44⟩,
  ⟨692, 20, 8, 8, 68⟩,
  ⟨692, 32, 8, 8, 44⟩,
  ⟨692, 36, 8, 8, 68⟩,
  ⟨692, 128, 8, 8, 44⟩,
  ⟨692, 132, 8, 8, 68⟩,
  ⟨692, 144, 8, 8, 70⟩,
  ⟨692, 148, 8, 10, 80⟩,
  ⟨692, 160, 8, 10, 70⟩,
  ⟨692, 164, 8, 10, 80⟩,
  ⟨692, 512, 8, 8, 44⟩,
  ⟨692, 516, 8, 8, 68⟩,
  ⟨692, 528, 8, 8, 70⟩,
  ⟨692, 532, 8, 10, 80⟩,
  ⟨692, 544, 8, 10, 70⟩,
  ⟨692, 548, 8, 10, 80⟩,
  ⟨692, 640, 6, 10, 62⟩,
  ⟨692, 644, 6, 10, 72⟩,
  ⟨692, 656, 6, 10, 70⟩,
  ⟨692, 660, 6, 10, 68⟩,
  ⟨692, 672, 6, 10, 68⟩,
  ⟨692, 676, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L7Range691Keys : erdos1011PriceS10A5L7Range691Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range691Domain 691 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range691Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range691Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range691 {R J : Nat}
    (hR : 691 ≤ R ∧ R < 693) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range691Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range691Keys erdos1011PriceS10A5L7Range691Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range691
