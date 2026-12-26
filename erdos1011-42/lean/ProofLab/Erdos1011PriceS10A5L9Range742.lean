import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range742Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range742Table : List Erdos1011PriceWitness := [
  ⟨742, 2, 6, 6, 36⟩,
  ⟨742, 4, 6, 6, 36⟩,
  ⟨742, 32, 6, 6, 36⟩,
  ⟨742, 34, 6, 6, 62⟩,
  ⟨742, 36, 6, 6, 60⟩,
  ⟨742, 64, 6, 6, 36⟩,
  ⟨742, 66, 6, 6, 64⟩,
  ⟨742, 68, 6, 6, 64⟩,
  ⟨742, 128, 6, 6, 36⟩,
  ⟨742, 130, 6, 6, 60⟩,
  ⟨742, 132, 6, 6, 62⟩,
  ⟨742, 160, 6, 6, 62⟩,
  ⟨742, 162, 6, 6, 78⟩,
  ⟨742, 164, 6, 6, 78⟩,
  ⟨742, 512, 6, 6, 36⟩,
  ⟨742, 514, 6, 6, 64⟩,
  ⟨742, 516, 6, 6, 64⟩,
  ⟨742, 544, 6, 6, 64⟩,
  ⟨742, 546, 4, 8, 78⟩,
  ⟨742, 548, 4, 8, 76⟩,
  ⟨742, 576, 4, 8, 64⟩,
  ⟨742, 578, 4, 8, 76⟩,
  ⟨742, 580, 4, 8, 76⟩,
  ⟨742, 640, 6, 6, 64⟩,
  ⟨742, 642, 4, 8, 76⟩,
  ⟨742, 644, 4, 8, 78⟩,
  ⟨742, 672, 4, 8, 78⟩,
  ⟨742, 674, 4, 8, 82⟩,
  ⟨742, 676, 4, 8, 82⟩,
  ⟨743, 1, 6, 4, 40⟩,
  ⟨743, 2, 4, 6, 42⟩,
  ⟨743, 4, 6, 4, 42⟩,
  ⟨743, 5, 4, 4, 66⟩,
  ⟨743, 32, 6, 4, 42⟩,
  ⟨743, 33, 4, 4, 66⟩,
  ⟨743, 34, 4, 6, 64⟩,
  ⟨743, 36, 4, 6, 64⟩,
  ⟨743, 37, 4, 6, 78⟩,
  ⟨743, 64, 4, 6, 42⟩,
  ⟨743, 65, 4, 6, 64⟩,
  ⟨743, 66, 4, 6, 64⟩,
  ⟨743, 68, 4, 6, 64⟩,
  ⟨743, 69, 4, 6, 80⟩,
  ⟨743, 128, 6, 4, 40⟩,
  ⟨743, 129, 4, 4, 68⟩,
  ⟨743, 130, 4, 6, 64⟩,
  ⟨743, 132, 4, 4, 66⟩,
  ⟨743, 133, 4, 6, 82⟩,
  ⟨743, 160, 4, 4, 66⟩,
  ⟨743, 161, 4, 6, 82⟩,
  ⟨743, 162, 4, 6, 80⟩,
  ⟨743, 164, 4, 6, 78⟩,
  ⟨743, 165, 4, 6, 90⟩,
  ⟨743, 512, 4, 6, 42⟩,
  ⟨743, 513, 4, 6, 64⟩,
  ⟨743, 514, 4, 6, 64⟩,
  ⟨743, 516, 4, 6, 64⟩,
  ⟨743, 517, 4, 6, 80⟩,
  ⟨743, 544, 4, 6, 64⟩,
  ⟨743, 545, 4, 6, 80⟩,
  ⟨743, 546, 4, 8, 80⟩,
  ⟨743, 548, 4, 6, 80⟩,
  ⟨743, 549, 4, 8, 88⟩,
  ⟨743, 576, 4, 6, 64⟩,
  ⟨743, 577, 4, 8, 80⟩,
  ⟨743, 578, 3, 8, 78⟩,
  ⟨743, 580, 4, 8, 80⟩,
  ⟨743, 581, 3, 8, 90⟩,
  ⟨743, 640, 4, 6, 64⟩,
  ⟨743, 641, 4, 6, 82⟩,
  ⟨743, 642, 4, 8, 80⟩,
  ⟨743, 644, 4, 6, 80⟩,
  ⟨743, 645, 4, 8, 92⟩,
  ⟨743, 672, 4, 6, 80⟩,
  ⟨743, 673, 4, 8, 92⟩,
  ⟨743, 674, 3, 8, 90⟩,
  ⟨743, 676, 4, 8, 88⟩,
  ⟨743, 677, 4, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range742Keys : erdos1011PriceS10A5L9Range742Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range742Domain 742 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range742Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range742Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range742 {R J : Nat}
    (hR : 742 ≤ R ∧ R < 744) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range742Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range742Keys erdos1011PriceS10A5L9Range742Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range742
