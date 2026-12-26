import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range681Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range681Table : List Erdos1011PriceWitness := [
  ⟨681, 1, 8, 6, 44⟩,
  ⟨681, 8, 8, 6, 44⟩,
  ⟨681, 9, 8, 6, 68⟩,
  ⟨681, 32, 8, 6, 42⟩,
  ⟨681, 33, 8, 6, 66⟩,
  ⟨681, 40, 8, 6, 68⟩,
  ⟨681, 41, 8, 6, 76⟩,
  ⟨681, 128, 8, 6, 42⟩,
  ⟨681, 129, 8, 6, 68⟩,
  ⟨681, 136, 8, 6, 66⟩,
  ⟨681, 137, 8, 6, 76⟩,
  ⟨681, 160, 8, 6, 64⟩,
  ⟨681, 161, 8, 6, 76⟩,
  ⟨681, 168, 8, 6, 76⟩,
  ⟨681, 169, 8, 8, 68⟩,
  ⟨681, 512, 6, 10, 38⟩,
  ⟨681, 513, 6, 10, 58⟩,
  ⟨681, 520, 6, 10, 58⟩,
  ⟨681, 521, 4, 10, 62⟩,
  ⟨681, 544, 6, 8, 60⟩,
  ⟨681, 545, 4, 8, 68⟩,
  ⟨681, 552, 4, 10, 68⟩,
  ⟨681, 553, 4, 10, 60⟩,
  ⟨681, 640, 6, 8, 60⟩,
  ⟨681, 641, 4, 10, 68⟩,
  ⟨681, 648, 4, 8, 68⟩,
  ⟨681, 649, 4, 10, 60⟩,
  ⟨681, 672, 6, 8, 68⟩,
  ⟨681, 673, 4, 10, 66⟩,
  ⟨681, 680, 4, 10, 66⟩,
  ⟨681, 681, 0, 10, 50⟩,
  ⟨682, 2, 8, 6, 44⟩,
  ⟨682, 8, 8, 6, 42⟩,
  ⟨682, 10, 8, 6, 68⟩,
  ⟨682, 32, 8, 6, 42⟩,
  ⟨682, 34, 8, 6, 66⟩,
  ⟨682, 40, 8, 6, 64⟩,
  ⟨682, 42, 8, 6, 76⟩,
  ⟨682, 128, 8, 6, 44⟩,
  ⟨682, 130, 8, 6, 68⟩,
  ⟨682, 136, 8, 6, 66⟩,
  ⟨682, 138, 8, 6, 76⟩,
  ⟨682, 160, 8, 6, 68⟩,
  ⟨682, 162, 8, 6, 76⟩,
  ⟨682, 168, 8, 6, 76⟩,
  ⟨682, 170, 8, 8, 68⟩,
  ⟨682, 512, 6, 10, 38⟩,
  ⟨682, 514, 6, 10, 58⟩,
  ⟨682, 520, 6, 8, 60⟩,
  ⟨682, 522, 4, 10, 68⟩,
  ⟨682, 544, 6, 8, 60⟩,
  ⟨682, 546, 4, 8, 68⟩,
  ⟨682, 552, 6, 8, 68⟩,
  ⟨682, 554, 4, 10, 66⟩,
  ⟨682, 640, 6, 10, 58⟩,
  ⟨682, 642, 4, 10, 62⟩,
  ⟨682, 648, 4, 8, 68⟩,
  ⟨682, 650, 4, 10, 60⟩,
  ⟨682, 672, 4, 10, 68⟩,
  ⟨682, 674, 4, 10, 60⟩,
  ⟨682, 680, 4, 10, 66⟩,
  ⟨682, 682, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L9Range681Keys : erdos1011PriceS10A5L9Range681Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range681Domain 681 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range681Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range681Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range681 {R J : Nat}
    (hR : 681 ≤ R ∧ R < 683) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range681Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range681Keys erdos1011PriceS10A5L9Range681Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range681
