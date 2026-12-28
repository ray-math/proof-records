import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range675Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range675Table : List Erdos1011PriceWitness := [
  ⟨675, 1, 8, 8, 40⟩,
  ⟨675, 2, 8, 8, 40⟩,
  ⟨675, 32, 8, 8, 40⟩,
  ⟨675, 33, 8, 8, 64⟩,
  ⟨675, 34, 8, 8, 64⟩,
  ⟨675, 128, 8, 8, 40⟩,
  ⟨675, 129, 8, 8, 64⟩,
  ⟨675, 130, 8, 8, 64⟩,
  ⟨675, 160, 8, 8, 64⟩,
  ⟨675, 161, 8, 8, 72⟩,
  ⟨675, 162, 8, 8, 72⟩,
  ⟨675, 512, 8, 8, 40⟩,
  ⟨675, 513, 8, 8, 64⟩,
  ⟨675, 514, 8, 8, 64⟩,
  ⟨675, 544, 8, 8, 64⟩,
  ⟨675, 545, 8, 8, 72⟩,
  ⟨675, 546, 8, 8, 72⟩,
  ⟨675, 640, 8, 8, 64⟩,
  ⟨675, 641, 8, 8, 72⟩,
  ⟨675, 642, 8, 8, 72⟩,
  ⟨675, 672, 6, 8, 68⟩,
  ⟨675, 673, 6, 8, 60⟩,
  ⟨675, 674, 6, 8, 60⟩,
  ⟨676, 4, 8, 8, 32⟩,
  ⟨676, 32, 8, 8, 32⟩,
  ⟨676, 36, 8, 8, 48⟩,
  ⟨676, 128, 8, 8, 32⟩,
  ⟨676, 132, 8, 8, 48⟩,
  ⟨676, 160, 8, 8, 48⟩,
  ⟨676, 164, 8, 8, 48⟩,
  ⟨676, 512, 8, 8, 32⟩,
  ⟨676, 516, 8, 8, 48⟩,
  ⟨676, 544, 8, 8, 48⟩,
  ⟨676, 548, 8, 8, 48⟩,
  ⟨676, 640, 8, 8, 48⟩,
  ⟨676, 644, 8, 8, 48⟩,
  ⟨676, 672, 6, 8, 46⟩,
  ⟨676, 676, 0, 8, 32⟩,
  ⟨677, 1, 8, 6, 40⟩,
  ⟨677, 4, 8, 6, 40⟩,
  ⟨677, 5, 8, 8, 64⟩,
  ⟨677, 32, 8, 8, 40⟩,
  ⟨677, 33, 8, 8, 64⟩,
  ⟨677, 36, 8, 8, 64⟩,
  ⟨677, 37, 8, 8, 72⟩,
  ⟨677, 128, 8, 8, 40⟩,
  ⟨677, 129, 8, 8, 64⟩,
  ⟨677, 132, 8, 8, 64⟩,
  ⟨677, 133, 8, 8, 72⟩,
  ⟨677, 160, 8, 8, 64⟩,
  ⟨677, 161, 8, 8, 72⟩,
  ⟨677, 164, 8, 8, 72⟩,
  ⟨677, 165, 8, 8, 64⟩,
  ⟨677, 512, 8, 8, 40⟩,
  ⟨677, 513, 8, 8, 64⟩,
  ⟨677, 516, 8, 8, 64⟩,
  ⟨677, 517, 8, 8, 72⟩,
  ⟨677, 544, 8, 8, 64⟩,
  ⟨677, 545, 8, 8, 72⟩,
  ⟨677, 548, 8, 8, 72⟩,
  ⟨677, 549, 8, 8, 64⟩,
  ⟨677, 640, 8, 8, 64⟩,
  ⟨677, 641, 8, 8, 72⟩,
  ⟨677, 644, 8, 8, 72⟩,
  ⟨677, 645, 8, 8, 64⟩,
  ⟨677, 672, 6, 8, 64⟩,
  ⟨677, 673, 4, 8, 58⟩,
  ⟨677, 676, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range675Keys : erdos1011PriceS10A4L5Range675Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range675Domain 675 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range675Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range675Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range675 {R J : Nat}
    (hR : 675 ≤ R ∧ R < 678) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range675Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range675Keys erdos1011PriceS10A4L5Range675Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range675
