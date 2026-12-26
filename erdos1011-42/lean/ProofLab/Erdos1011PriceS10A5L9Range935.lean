import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range935Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range935Table : List Erdos1011PriceWitness := [
  ⟨935, 1, 6, 6, 42⟩,
  ⟨935, 2, 6, 6, 42⟩,
  ⟨935, 4, 6, 4, 42⟩,
  ⟨935, 5, 4, 6, 66⟩,
  ⟨935, 32, 6, 2, 40⟩,
  ⟨935, 33, 4, 6, 66⟩,
  ⟨935, 34, 4, 6, 66⟩,
  ⟨935, 36, 4, 4, 66⟩,
  ⟨935, 37, 4, 6, 80⟩,
  ⟨935, 128, 6, 4, 40⟩,
  ⟨935, 129, 4, 6, 66⟩,
  ⟨935, 130, 4, 6, 66⟩,
  ⟨935, 132, 4, 4, 68⟩,
  ⟨935, 133, 4, 6, 82⟩,
  ⟨935, 160, 4, 4, 68⟩,
  ⟨935, 161, 4, 6, 82⟩,
  ⟨935, 162, 4, 6, 82⟩,
  ⟨935, 164, 4, 6, 82⟩,
  ⟨935, 165, 4, 6, 92⟩,
  ⟨935, 256, 6, 6, 42⟩,
  ⟨935, 258, 4, 6, 66⟩,
  ⟨935, 260, 4, 6, 66⟩,
  ⟨935, 288, 4, 6, 66⟩,
  ⟨935, 290, 4, 6, 82⟩,
  ⟨935, 292, 4, 6, 80⟩,
  ⟨935, 512, 6, 6, 42⟩,
  ⟨935, 513, 4, 6, 66⟩,
  ⟨935, 514, 4, 6, 66⟩,
  ⟨935, 516, 4, 6, 66⟩,
  ⟨935, 517, 4, 8, 82⟩,
  ⟨935, 544, 4, 6, 66⟩,
  ⟨935, 545, 4, 6, 82⟩,
  ⟨935, 546, 4, 6, 82⟩,
  ⟨935, 548, 4, 6, 80⟩,
  ⟨935, 549, 4, 8, 90⟩,
  ⟨935, 640, 4, 6, 66⟩,
  ⟨935, 641, 4, 8, 82⟩,
  ⟨935, 642, 4, 8, 82⟩,
  ⟨935, 644, 4, 6, 82⟩,
  ⟨935, 645, 4, 8, 92⟩,
  ⟨935, 672, 4, 6, 82⟩,
  ⟨935, 673, 4, 8, 92⟩,
  ⟨935, 674, 4, 8, 92⟩,
  ⟨935, 676, 4, 6, 92⟩,
  ⟨935, 677, 4, 8, 96⟩,
  ⟨935, 768, 4, 6, 66⟩,
  ⟨935, 770, 4, 8, 82⟩,
  ⟨935, 772, 4, 8, 82⟩,
  ⟨935, 800, 4, 6, 82⟩,
  ⟨935, 802, 3, 8, 92⟩,
  ⟨935, 804, 3, 8, 90⟩,
  ⟨936, 8, 8, 6, 40⟩,
  ⟨936, 32, 8, 4, 40⟩,
  ⟨936, 40, 8, 6, 62⟩,
  ⟨936, 128, 8, 6, 42⟩,
  ⟨936, 136, 8, 6, 64⟩,
  ⟨936, 160, 8, 6, 66⟩,
  ⟨936, 168, 8, 8, 74⟩,
  ⟨936, 256, 8, 8, 42⟩,
  ⟨936, 264, 8, 8, 66⟩,
  ⟨936, 288, 8, 6, 66⟩,
  ⟨936, 296, 8, 8, 74⟩,
  ⟨936, 512, 6, 8, 40⟩,
  ⟨936, 520, 6, 8, 60⟩,
  ⟨936, 544, 6, 8, 60⟩,
  ⟨936, 552, 6, 8, 68⟩,
  ⟨936, 640, 6, 8, 60⟩,
  ⟨936, 648, 6, 8, 68⟩,
  ⟨936, 672, 6, 8, 70⟩,
  ⟨936, 680, 6, 10, 68⟩,
  ⟨936, 768, 6, 10, 58⟩,
  ⟨936, 776, 4, 10, 68⟩,
  ⟨936, 800, 6, 8, 68⟩,
  ⟨936, 808, 6, 10, 66⟩]

theorem erdos1011PriceS10A5L9Range935Keys : erdos1011PriceS10A5L9Range935Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range935Domain 935 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range935Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range935Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range935 {R J : Nat}
    (hR : 935 ≤ R ∧ R < 937) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range935Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range935Keys erdos1011PriceS10A5L9Range935Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range935
