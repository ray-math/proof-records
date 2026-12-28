import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range605Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range605Table : List Erdos1011PriceWitness := [
  ⟨605, 1, 6, 4, 44⟩,
  ⟨605, 4, 6, 6, 44⟩,
  ⟨605, 5, 6, 6, 70⟩,
  ⟨605, 8, 6, 8, 42⟩,
  ⟨605, 9, 6, 8, 68⟩,
  ⟨605, 16, 6, 6, 44⟩,
  ⟨605, 17, 6, 6, 68⟩,
  ⟨605, 20, 6, 6, 68⟩,
  ⟨605, 21, 6, 6, 84⟩,
  ⟨605, 64, 6, 4, 44⟩,
  ⟨605, 65, 6, 4, 68⟩,
  ⟨605, 68, 6, 6, 68⟩,
  ⟨605, 69, 6, 6, 82⟩,
  ⟨605, 72, 6, 8, 68⟩,
  ⟨605, 73, 6, 8, 82⟩,
  ⟨605, 80, 6, 6, 70⟩,
  ⟨605, 81, 6, 6, 82⟩,
  ⟨605, 84, 6, 6, 84⟩,
  ⟨605, 85, 6, 8, 88⟩,
  ⟨605, 512, 6, 8, 42⟩,
  ⟨605, 513, 6, 8, 68⟩,
  ⟨605, 516, 6, 8, 68⟩,
  ⟨605, 517, 6, 8, 84⟩,
  ⟨605, 520, 4, 8, 64⟩,
  ⟨605, 521, 4, 8, 76⟩,
  ⟨605, 528, 6, 8, 68⟩,
  ⟨605, 529, 6, 8, 82⟩,
  ⟨605, 532, 4, 8, 82⟩,
  ⟨605, 533, 4, 8, 88⟩,
  ⟨605, 576, 6, 8, 68⟩,
  ⟨605, 577, 6, 8, 82⟩,
  ⟨605, 580, 6, 8, 82⟩,
  ⟨605, 581, 6, 8, 86⟩,
  ⟨605, 584, 4, 8, 76⟩,
  ⟨605, 585, 4, 8, 80⟩,
  ⟨605, 592, 6, 8, 84⟩,
  ⟨605, 593, 6, 8, 86⟩,
  ⟨605, 596, 4, 8, 88⟩,
  ⟨605, 597, 6, 8, 84⟩,
  ⟨606, 2, 6, 6, 42⟩,
  ⟨606, 4, 6, 6, 42⟩,
  ⟨606, 8, 6, 6, 42⟩,
  ⟨606, 10, 6, 8, 68⟩,
  ⟨606, 16, 6, 4, 42⟩,
  ⟨606, 18, 6, 6, 66⟩,
  ⟨606, 20, 6, 6, 68⟩,
  ⟨606, 64, 6, 4, 40⟩,
  ⟨606, 66, 6, 6, 66⟩,
  ⟨606, 68, 6, 6, 66⟩,
  ⟨606, 72, 6, 6, 66⟩,
  ⟨606, 74, 6, 8, 82⟩,
  ⟨606, 80, 6, 6, 66⟩,
  ⟨606, 82, 6, 6, 80⟩,
  ⟨606, 84, 6, 8, 82⟩,
  ⟨606, 512, 6, 6, 42⟩,
  ⟨606, 514, 6, 8, 68⟩,
  ⟨606, 516, 4, 8, 68⟩,
  ⟨606, 520, 4, 8, 68⟩,
  ⟨606, 522, 4, 8, 80⟩,
  ⟨606, 528, 6, 6, 68⟩,
  ⟨606, 530, 6, 8, 82⟩,
  ⟨606, 532, 4, 8, 80⟩,
  ⟨606, 576, 6, 6, 66⟩,
  ⟨606, 578, 6, 8, 82⟩,
  ⟨606, 580, 4, 8, 80⟩,
  ⟨606, 584, 4, 8, 80⟩,
  ⟨606, 586, 4, 8, 86⟩,
  ⟨606, 592, 6, 8, 82⟩,
  ⟨606, 594, 6, 8, 86⟩,
  ⟨606, 596, 4, 8, 88⟩]

theorem erdos1011PriceS10A5L9Range605Keys : erdos1011PriceS10A5L9Range605Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range605Domain 605 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range605Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range605Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range605 {R J : Nat}
    (hR : 605 ≤ R ∧ R < 607) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range605Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range605Keys erdos1011PriceS10A5L9Range605Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range605
