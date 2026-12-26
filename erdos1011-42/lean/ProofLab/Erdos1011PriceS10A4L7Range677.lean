import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range677Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range677Table : List Erdos1011PriceWitness := [
  ⟨677, 1, 8, 6, 38⟩,
  ⟨677, 4, 8, 6, 40⟩,
  ⟨677, 5, 8, 6, 64⟩,
  ⟨677, 32, 8, 6, 40⟩,
  ⟨677, 33, 8, 6, 64⟩,
  ⟨677, 36, 8, 6, 64⟩,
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
  ⟨677, 640, 6, 8, 56⟩,
  ⟨677, 641, 6, 8, 64⟩,
  ⟨677, 644, 4, 8, 62⟩,
  ⟨677, 645, 4, 8, 58⟩,
  ⟨677, 672, 4, 8, 62⟩,
  ⟨677, 673, 4, 8, 58⟩,
  ⟨677, 676, 4, 8, 52⟩,
  ⟨678, 2, 8, 8, 40⟩,
  ⟨678, 4, 8, 8, 40⟩,
  ⟨678, 32, 8, 6, 40⟩,
  ⟨678, 34, 8, 8, 64⟩,
  ⟨678, 36, 8, 8, 64⟩,
  ⟨678, 128, 8, 8, 40⟩,
  ⟨678, 130, 8, 8, 64⟩,
  ⟨678, 132, 8, 8, 64⟩,
  ⟨678, 160, 8, 8, 64⟩,
  ⟨678, 162, 6, 8, 72⟩,
  ⟨678, 164, 6, 8, 72⟩,
  ⟨678, 512, 8, 8, 40⟩,
  ⟨678, 514, 8, 8, 64⟩,
  ⟨678, 516, 8, 8, 64⟩,
  ⟨678, 544, 8, 8, 64⟩,
  ⟨678, 546, 6, 8, 72⟩,
  ⟨678, 548, 6, 8, 72⟩,
  ⟨678, 640, 6, 8, 62⟩,
  ⟨678, 642, 6, 8, 66⟩,
  ⟨678, 644, 6, 8, 66⟩,
  ⟨678, 672, 6, 8, 68⟩,
  ⟨678, 674, 6, 8, 60⟩,
  ⟨678, 676, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range677Keys : erdos1011PriceS10A4L7Range677Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range677Domain 677 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range677Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range677Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range677 {R J : Nat}
    (hR : 677 ≤ R ∧ R < 679) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range677Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range677Keys erdos1011PriceS10A4L7Range677Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range677
