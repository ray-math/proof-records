import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range681Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range681Table : List Erdos1011PriceWitness := [
  ⟨681, 1, 8, 6, 48⟩,
  ⟨681, 8, 8, 6, 48⟩,
  ⟨681, 9, 8, 6, 72⟩,
  ⟨681, 32, 8, 6, 46⟩,
  ⟨681, 33, 8, 6, 72⟩,
  ⟨681, 40, 8, 6, 72⟩,
  ⟨681, 41, 8, 8, 80⟩,
  ⟨681, 128, 8, 10, 46⟩,
  ⟨681, 129, 8, 10, 72⟩,
  ⟨681, 136, 8, 10, 72⟩,
  ⟨681, 137, 8, 10, 82⟩,
  ⟨681, 160, 8, 8, 72⟩,
  ⟨681, 161, 8, 10, 82⟩,
  ⟨681, 168, 8, 10, 82⟩,
  ⟨681, 169, 8, 10, 76⟩,
  ⟨681, 512, 8, 10, 46⟩,
  ⟨681, 513, 8, 10, 72⟩,
  ⟨681, 520, 8, 10, 72⟩,
  ⟨681, 521, 8, 10, 82⟩,
  ⟨681, 544, 8, 8, 72⟩,
  ⟨681, 545, 8, 10, 82⟩,
  ⟨681, 552, 8, 10, 82⟩,
  ⟨681, 553, 8, 10, 76⟩,
  ⟨681, 640, 6, 10, 60⟩,
  ⟨681, 641, 4, 10, 68⟩,
  ⟨681, 648, 4, 10, 68⟩,
  ⟨681, 649, 4, 10, 60⟩,
  ⟨681, 672, 6, 10, 70⟩,
  ⟨681, 673, 4, 10, 66⟩,
  ⟨681, 680, 4, 10, 66⟩,
  ⟨681, 681, 0, 10, 50⟩,
  ⟨682, 2, 8, 6, 48⟩,
  ⟨682, 8, 8, 6, 46⟩,
  ⟨682, 10, 8, 6, 72⟩,
  ⟨682, 32, 8, 6, 48⟩,
  ⟨682, 34, 8, 6, 72⟩,
  ⟨682, 40, 8, 6, 72⟩,
  ⟨682, 42, 8, 8, 80⟩,
  ⟨682, 128, 8, 10, 46⟩,
  ⟨682, 130, 8, 10, 72⟩,
  ⟨682, 136, 8, 8, 72⟩,
  ⟨682, 138, 8, 10, 82⟩,
  ⟨682, 160, 8, 10, 72⟩,
  ⟨682, 162, 8, 10, 82⟩,
  ⟨682, 168, 8, 10, 82⟩,
  ⟨682, 170, 8, 10, 76⟩,
  ⟨682, 512, 8, 10, 46⟩,
  ⟨682, 514, 8, 10, 72⟩,
  ⟨682, 520, 8, 8, 72⟩,
  ⟨682, 522, 8, 10, 82⟩,
  ⟨682, 544, 8, 10, 72⟩,
  ⟨682, 546, 8, 10, 82⟩,
  ⟨682, 552, 8, 10, 82⟩,
  ⟨682, 554, 8, 10, 76⟩,
  ⟨682, 640, 6, 10, 60⟩,
  ⟨682, 642, 4, 10, 68⟩,
  ⟨682, 648, 6, 10, 70⟩,
  ⟨682, 650, 4, 10, 66⟩,
  ⟨682, 672, 4, 10, 68⟩,
  ⟨682, 674, 4, 10, 60⟩,
  ⟨682, 680, 4, 10, 66⟩,
  ⟨682, 682, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L7Range681Keys : erdos1011PriceS10A5L7Range681Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range681Domain 681 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range681Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range681Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range681 {R J : Nat}
    (hR : 681 ≤ R ∧ R < 683) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range681Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range681Keys erdos1011PriceS10A5L7Range681Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range681
