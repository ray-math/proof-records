import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange675Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange675Table : List Erdos1011PriceWitness := [
  ⟨675, 1, 8, 8, 46⟩,
  ⟨675, 2, 8, 8, 46⟩,
  ⟨675, 32, 8, 8, 46⟩,
  ⟨675, 33, 8, 10, 72⟩,
  ⟨675, 34, 8, 10, 72⟩,
  ⟨675, 128, 8, 8, 46⟩,
  ⟨675, 129, 8, 10, 72⟩,
  ⟨675, 130, 8, 10, 72⟩,
  ⟨675, 160, 8, 10, 72⟩,
  ⟨675, 161, 8, 10, 86⟩,
  ⟨675, 162, 8, 10, 86⟩,
  ⟨675, 512, 8, 8, 46⟩,
  ⟨675, 513, 8, 10, 72⟩,
  ⟨675, 514, 8, 10, 72⟩,
  ⟨675, 544, 8, 10, 72⟩,
  ⟨675, 545, 8, 10, 86⟩,
  ⟨675, 546, 8, 10, 86⟩,
  ⟨675, 640, 8, 10, 72⟩,
  ⟨675, 641, 8, 10, 86⟩,
  ⟨675, 642, 8, 10, 86⟩,
  ⟨675, 672, 6, 12, 82⟩,
  ⟨675, 673, 6, 12, 82⟩,
  ⟨675, 674, 6, 12, 82⟩,
  ⟨676, 4, 10, 8, 38⟩,
  ⟨676, 32, 10, 10, 40⟩,
  ⟨676, 36, 10, 10, 60⟩,
  ⟨676, 128, 10, 10, 40⟩,
  ⟨676, 132, 10, 10, 60⟩,
  ⟨676, 160, 8, 12, 62⟩,
  ⟨676, 164, 8, 12, 66⟩,
  ⟨676, 512, 10, 10, 40⟩,
  ⟨676, 516, 10, 10, 60⟩,
  ⟨676, 544, 8, 12, 62⟩,
  ⟨676, 548, 8, 12, 66⟩,
  ⟨676, 640, 8, 12, 62⟩,
  ⟨676, 644, 8, 12, 66⟩,
  ⟨676, 672, 6, 12, 64⟩,
  ⟨676, 676, 0, 14, 56⟩,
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
  ⟨677, 160, 8, 10, 76⟩,
  ⟨677, 161, 8, 10, 88⟩,
  ⟨677, 164, 8, 10, 88⟩,
  ⟨677, 165, 8, 12, 84⟩,
  ⟨677, 512, 8, 10, 50⟩,
  ⟨677, 513, 8, 10, 76⟩,
  ⟨677, 516, 8, 10, 76⟩,
  ⟨677, 517, 8, 10, 86⟩,
  ⟨677, 544, 8, 10, 76⟩,
  ⟨677, 545, 8, 10, 88⟩,
  ⟨677, 548, 8, 10, 88⟩,
  ⟨677, 549, 8, 12, 84⟩,
  ⟨677, 640, 8, 10, 76⟩,
  ⟨677, 641, 8, 10, 88⟩,
  ⟨677, 644, 8, 10, 88⟩,
  ⟨677, 645, 8, 12, 84⟩,
  ⟨677, 672, 6, 12, 80⟩,
  ⟨677, 673, 4, 12, 80⟩,
  ⟨677, 676, 4, 12, 80⟩,
  ⟨677, 677, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange675Keys : erdos1011PriceS10A7L5EdgeRange675Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange675Domain 675 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange675Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange675Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange675 {R J : Nat}
    (hR : 675 ≤ R ∧ R < 678) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange675Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange675Keys erdos1011PriceS10A7L5EdgeRange675Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange675
