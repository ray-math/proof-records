import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range675Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range675Table : List Erdos1011PriceWitness := [
  ⟨675, 1, 8, 8, 46⟩,
  ⟨675, 2, 8, 8, 46⟩,
  ⟨675, 32, 8, 8, 46⟩,
  ⟨675, 33, 8, 10, 72⟩,
  ⟨675, 34, 8, 10, 72⟩,
  ⟨675, 128, 8, 8, 46⟩,
  ⟨675, 129, 8, 10, 72⟩,
  ⟨675, 130, 8, 10, 72⟩,
  ⟨675, 160, 8, 10, 70⟩,
  ⟨675, 161, 8, 10, 80⟩,
  ⟨675, 162, 8, 10, 80⟩,
  ⟨675, 512, 8, 8, 46⟩,
  ⟨675, 513, 8, 10, 72⟩,
  ⟨675, 514, 8, 10, 72⟩,
  ⟨675, 544, 8, 10, 70⟩,
  ⟨675, 545, 8, 10, 80⟩,
  ⟨675, 546, 8, 10, 80⟩,
  ⟨675, 640, 8, 10, 70⟩,
  ⟨675, 641, 8, 10, 80⟩,
  ⟨675, 642, 8, 10, 80⟩,
  ⟨675, 672, 6, 10, 74⟩,
  ⟨675, 673, 6, 10, 68⟩,
  ⟨675, 674, 6, 10, 68⟩,
  ⟨676, 4, 10, 8, 38⟩,
  ⟨676, 32, 10, 10, 40⟩,
  ⟨676, 36, 10, 10, 60⟩,
  ⟨676, 128, 10, 10, 40⟩,
  ⟨676, 132, 10, 10, 60⟩,
  ⟨676, 160, 8, 10, 58⟩,
  ⟨676, 164, 8, 10, 60⟩,
  ⟨676, 512, 10, 10, 40⟩,
  ⟨676, 516, 10, 10, 60⟩,
  ⟨676, 544, 8, 10, 58⟩,
  ⟨676, 548, 8, 10, 60⟩,
  ⟨676, 640, 8, 10, 58⟩,
  ⟨676, 644, 8, 10, 60⟩,
  ⟨676, 672, 6, 10, 52⟩,
  ⟨676, 676, 0, 10, 40⟩,
  ⟨677, 1, 10, 6, 48⟩,
  ⟨677, 4, 10, 6, 48⟩,
  ⟨677, 5, 8, 8, 76⟩,
  ⟨677, 32, 8, 10, 50⟩,
  ⟨677, 33, 8, 10, 76⟩,
  ⟨677, 36, 8, 10, 76⟩,
  ⟨677, 37, 8, 10, 86⟩,
  ⟨677, 128, 8, 10, 50⟩,
  ⟨677, 129, 8, 10, 76⟩,
  ⟨677, 132, 8, 10, 76⟩,
  ⟨677, 133, 8, 10, 86⟩,
  ⟨677, 160, 8, 10, 72⟩,
  ⟨677, 161, 8, 10, 82⟩,
  ⟨677, 164, 8, 10, 82⟩,
  ⟨677, 165, 8, 10, 76⟩,
  ⟨677, 512, 8, 10, 50⟩,
  ⟨677, 513, 8, 10, 76⟩,
  ⟨677, 516, 8, 10, 76⟩,
  ⟨677, 517, 8, 10, 86⟩,
  ⟨677, 544, 8, 10, 72⟩,
  ⟨677, 545, 8, 10, 82⟩,
  ⟨677, 548, 8, 10, 82⟩,
  ⟨677, 549, 8, 10, 76⟩,
  ⟨677, 640, 8, 10, 72⟩,
  ⟨677, 641, 8, 10, 82⟩,
  ⟨677, 644, 8, 10, 82⟩,
  ⟨677, 645, 8, 10, 76⟩,
  ⟨677, 672, 6, 10, 70⟩,
  ⟨677, 673, 4, 10, 66⟩,
  ⟨677, 676, 4, 10, 66⟩,
  ⟨677, 677, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range675Keys : erdos1011PriceS10A5L5Range675Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range675Domain 675 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range675Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range675Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range675 {R J : Nat}
    (hR : 675 ≤ R ∧ R < 678) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range675Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range675Keys erdos1011PriceS10A5L5Range675Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range675
