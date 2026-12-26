import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range674Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range674Table : List Erdos1011PriceWitness := [
  ⟨674, 2, 10, 8, 38⟩,
  ⟨674, 32, 10, 8, 38⟩,
  ⟨674, 34, 8, 8, 56⟩,
  ⟨674, 128, 8, 10, 38⟩,
  ⟨674, 130, 8, 10, 56⟩,
  ⟨674, 160, 8, 10, 56⟩,
  ⟨674, 162, 8, 10, 58⟩,
  ⟨674, 512, 8, 10, 38⟩,
  ⟨674, 514, 8, 10, 56⟩,
  ⟨674, 544, 8, 10, 56⟩,
  ⟨674, 546, 8, 10, 58⟩,
  ⟨674, 640, 6, 10, 52⟩,
  ⟨674, 642, 6, 10, 52⟩,
  ⟨674, 672, 6, 10, 52⟩,
  ⟨674, 674, 0, 10, 40⟩,
  ⟨675, 1, 8, 6, 44⟩,
  ⟨675, 2, 8, 8, 44⟩,
  ⟨675, 32, 8, 6, 42⟩,
  ⟨675, 33, 8, 8, 68⟩,
  ⟨675, 34, 8, 8, 68⟩,
  ⟨675, 128, 8, 8, 44⟩,
  ⟨675, 129, 8, 8, 70⟩,
  ⟨675, 130, 8, 10, 70⟩,
  ⟨675, 160, 8, 8, 68⟩,
  ⟨675, 161, 8, 10, 80⟩,
  ⟨675, 162, 8, 10, 80⟩,
  ⟨675, 512, 8, 8, 44⟩,
  ⟨675, 513, 8, 8, 70⟩,
  ⟨675, 514, 8, 10, 70⟩,
  ⟨675, 544, 8, 8, 68⟩,
  ⟨675, 545, 8, 10, 80⟩,
  ⟨675, 546, 8, 10, 80⟩,
  ⟨675, 640, 6, 10, 62⟩,
  ⟨675, 641, 6, 10, 70⟩,
  ⟨675, 642, 6, 10, 68⟩,
  ⟨675, 672, 6, 10, 72⟩,
  ⟨675, 673, 6, 10, 68⟩,
  ⟨675, 674, 6, 10, 66⟩,
  ⟨676, 4, 10, 8, 38⟩,
  ⟨676, 32, 10, 8, 38⟩,
  ⟨676, 36, 8, 8, 56⟩,
  ⟨676, 128, 8, 10, 38⟩,
  ⟨676, 132, 8, 10, 56⟩,
  ⟨676, 160, 8, 10, 56⟩,
  ⟨676, 164, 8, 10, 58⟩,
  ⟨676, 512, 8, 10, 38⟩,
  ⟨676, 516, 8, 10, 56⟩,
  ⟨676, 544, 8, 10, 56⟩,
  ⟨676, 548, 8, 10, 58⟩,
  ⟨676, 640, 6, 10, 52⟩,
  ⟨676, 644, 6, 10, 52⟩,
  ⟨676, 672, 6, 10, 52⟩,
  ⟨676, 676, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range674Keys : erdos1011PriceS10A5L7Range674Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range674Domain 674 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range674Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range674Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range674 {R J : Nat}
    (hR : 674 ≤ R ∧ R < 677) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range674Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range674Keys erdos1011PriceS10A5L7Range674Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range674
