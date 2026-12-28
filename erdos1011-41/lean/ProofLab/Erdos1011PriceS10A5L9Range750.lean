import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range750Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range750Table : List Erdos1011PriceWitness := [
  ⟨750, 2, 6, 4, 42⟩,
  ⟨750, 4, 4, 6, 42⟩,
  ⟨750, 8, 6, 4, 40⟩,
  ⟨750, 10, 4, 4, 66⟩,
  ⟨750, 32, 6, 4, 40⟩,
  ⟨750, 34, 4, 4, 66⟩,
  ⟨750, 36, 4, 6, 64⟩,
  ⟨750, 40, 4, 4, 68⟩,
  ⟨750, 42, 4, 6, 82⟩,
  ⟨750, 64, 4, 6, 42⟩,
  ⟨750, 66, 4, 6, 64⟩,
  ⟨750, 68, 4, 6, 64⟩,
  ⟨750, 72, 4, 6, 64⟩,
  ⟨750, 74, 4, 6, 80⟩,
  ⟨750, 128, 6, 4, 42⟩,
  ⟨750, 130, 4, 6, 64⟩,
  ⟨750, 132, 4, 6, 64⟩,
  ⟨750, 136, 4, 4, 66⟩,
  ⟨750, 138, 4, 6, 78⟩,
  ⟨750, 160, 4, 4, 66⟩,
  ⟨750, 162, 4, 6, 78⟩,
  ⟨750, 164, 4, 6, 80⟩,
  ⟨750, 168, 4, 6, 82⟩,
  ⟨750, 170, 4, 6, 90⟩,
  ⟨750, 512, 4, 6, 42⟩,
  ⟨750, 514, 4, 6, 64⟩,
  ⟨750, 516, 4, 6, 64⟩,
  ⟨750, 520, 4, 6, 64⟩,
  ⟨750, 522, 4, 6, 80⟩,
  ⟨750, 544, 4, 6, 64⟩,
  ⟨750, 546, 4, 6, 80⟩,
  ⟨750, 548, 4, 8, 80⟩,
  ⟨750, 552, 4, 6, 82⟩,
  ⟨750, 554, 4, 8, 92⟩,
  ⟨750, 576, 4, 6, 64⟩,
  ⟨750, 578, 4, 8, 80⟩,
  ⟨750, 580, 3, 8, 78⟩,
  ⟨750, 584, 4, 8, 80⟩,
  ⟨750, 586, 3, 8, 90⟩,
  ⟨750, 640, 4, 6, 64⟩,
  ⟨750, 642, 4, 6, 80⟩,
  ⟨750, 644, 4, 8, 80⟩,
  ⟨750, 648, 4, 6, 80⟩,
  ⟨750, 650, 4, 8, 88⟩,
  ⟨750, 672, 4, 6, 80⟩,
  ⟨750, 674, 4, 8, 88⟩,
  ⟨750, 676, 3, 8, 90⟩,
  ⟨750, 680, 4, 8, 92⟩,
  ⟨750, 682, 4, 8, 94⟩]

theorem erdos1011PriceS10A5L9Range750Keys : erdos1011PriceS10A5L9Range750Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range750Domain 750 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range750Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range750Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range750 {R J : Nat}
    (hR : 750 ≤ R ∧ R < 751) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range750Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range750Keys erdos1011PriceS10A5L9Range750Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range750
