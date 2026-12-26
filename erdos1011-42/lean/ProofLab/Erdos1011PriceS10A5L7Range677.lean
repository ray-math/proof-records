import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range677Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range677Table : List Erdos1011PriceWitness := [
  ⟨677, 1, 8, 6, 46⟩,
  ⟨677, 4, 8, 6, 48⟩,
  ⟨677, 5, 8, 6, 72⟩,
  ⟨677, 32, 8, 6, 48⟩,
  ⟨677, 33, 8, 6, 72⟩,
  ⟨677, 36, 8, 6, 72⟩,
  ⟨677, 37, 8, 8, 80⟩,
  ⟨677, 128, 8, 10, 46⟩,
  ⟨677, 129, 8, 8, 72⟩,
  ⟨677, 132, 8, 10, 72⟩,
  ⟨677, 133, 8, 10, 82⟩,
  ⟨677, 160, 8, 10, 72⟩,
  ⟨677, 161, 8, 10, 82⟩,
  ⟨677, 164, 8, 10, 82⟩,
  ⟨677, 165, 8, 10, 76⟩,
  ⟨677, 512, 8, 10, 46⟩,
  ⟨677, 513, 8, 8, 72⟩,
  ⟨677, 516, 8, 10, 72⟩,
  ⟨677, 517, 8, 10, 82⟩,
  ⟨677, 544, 8, 10, 72⟩,
  ⟨677, 545, 8, 10, 82⟩,
  ⟨677, 548, 8, 10, 82⟩,
  ⟨677, 549, 8, 10, 76⟩,
  ⟨677, 640, 6, 10, 60⟩,
  ⟨677, 641, 6, 10, 70⟩,
  ⟨677, 644, 4, 10, 68⟩,
  ⟨677, 645, 4, 10, 66⟩,
  ⟨677, 672, 4, 10, 68⟩,
  ⟨677, 673, 4, 10, 66⟩,
  ⟨677, 676, 4, 10, 60⟩,
  ⟨677, 677, 0, 10, 50⟩,
  ⟨678, 2, 8, 8, 40⟩,
  ⟨678, 4, 8, 8, 40⟩,
  ⟨678, 32, 8, 6, 40⟩,
  ⟨678, 34, 8, 8, 64⟩,
  ⟨678, 36, 8, 8, 64⟩,
  ⟨678, 128, 8, 8, 40⟩,
  ⟨678, 130, 8, 8, 68⟩,
  ⟨678, 132, 8, 8, 68⟩,
  ⟨678, 160, 8, 8, 66⟩,
  ⟨678, 162, 6, 10, 78⟩,
  ⟨678, 164, 6, 10, 78⟩,
  ⟨678, 512, 8, 8, 40⟩,
  ⟨678, 514, 8, 8, 68⟩,
  ⟨678, 516, 8, 8, 68⟩,
  ⟨678, 544, 8, 8, 66⟩,
  ⟨678, 546, 6, 10, 78⟩,
  ⟨678, 548, 6, 10, 78⟩,
  ⟨678, 640, 6, 10, 66⟩,
  ⟨678, 642, 6, 10, 72⟩,
  ⟨678, 644, 6, 10, 72⟩,
  ⟨678, 672, 6, 10, 74⟩,
  ⟨678, 674, 6, 10, 68⟩,
  ⟨678, 676, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L7Range677Keys : erdos1011PriceS10A5L7Range677Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range677Domain 677 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range677Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range677Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range677 {R J : Nat}
    (hR : 677 ≤ R ∧ R < 679) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range677Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range677Keys erdos1011PriceS10A5L7Range677Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range677
