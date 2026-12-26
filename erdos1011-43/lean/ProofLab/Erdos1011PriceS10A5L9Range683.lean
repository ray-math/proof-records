import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range683Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range683Table : List Erdos1011PriceWitness := [
  ⟨683, 1, 8, 6, 50⟩,
  ⟨683, 2, 8, 6, 50⟩,
  ⟨683, 8, 8, 4, 48⟩,
  ⟨683, 9, 6, 6, 76⟩,
  ⟨683, 10, 6, 6, 78⟩,
  ⟨683, 32, 8, 4, 48⟩,
  ⟨683, 33, 6, 6, 76⟩,
  ⟨683, 34, 6, 6, 76⟩,
  ⟨683, 40, 6, 6, 76⟩,
  ⟨683, 41, 6, 6, 88⟩,
  ⟨683, 42, 6, 6, 92⟩,
  ⟨683, 128, 8, 4, 48⟩,
  ⟨683, 129, 6, 6, 78⟩,
  ⟨683, 130, 6, 6, 76⟩,
  ⟨683, 136, 6, 4, 76⟩,
  ⟨683, 137, 6, 6, 90⟩,
  ⟨683, 138, 6, 6, 90⟩,
  ⟨683, 160, 6, 6, 76⟩,
  ⟨683, 161, 6, 6, 92⟩,
  ⟨683, 162, 6, 6, 88⟩,
  ⟨683, 168, 6, 6, 88⟩,
  ⟨683, 169, 6, 6, 94⟩,
  ⟨683, 170, 6, 6, 94⟩,
  ⟨683, 512, 6, 8, 44⟩,
  ⟨683, 513, 4, 8, 68⟩,
  ⟨683, 514, 4, 8, 68⟩,
  ⟨683, 520, 6, 8, 70⟩,
  ⟨683, 521, 4, 8, 78⟩,
  ⟨683, 522, 4, 8, 80⟩,
  ⟨683, 544, 6, 8, 70⟩,
  ⟨683, 545, 4, 8, 78⟩,
  ⟨683, 546, 4, 8, 78⟩,
  ⟨683, 552, 4, 8, 84⟩,
  ⟨683, 553, 4, 8, 80⟩,
  ⟨683, 554, 4, 8, 84⟩,
  ⟨683, 640, 6, 8, 70⟩,
  ⟨683, 641, 4, 8, 80⟩,
  ⟨683, 642, 4, 8, 78⟩,
  ⟨683, 648, 4, 8, 84⟩,
  ⟨683, 649, 4, 8, 82⟩,
  ⟨683, 650, 4, 8, 82⟩,
  ⟨683, 672, 4, 8, 84⟩,
  ⟨683, 673, 4, 8, 84⟩,
  ⟨683, 674, 4, 8, 80⟩,
  ⟨683, 680, 4, 8, 86⟩,
  ⟨683, 681, 4, 8, 80⟩,
  ⟨683, 682, 4, 8, 80⟩,
  ⟨684, 4, 8, 8, 42⟩,
  ⟨684, 8, 8, 6, 42⟩,
  ⟨684, 32, 8, 4, 40⟩,
  ⟨684, 36, 8, 6, 66⟩,
  ⟨684, 40, 8, 6, 66⟩,
  ⟨684, 128, 8, 6, 40⟩,
  ⟨684, 132, 8, 8, 66⟩,
  ⟨684, 136, 8, 6, 64⟩,
  ⟨684, 160, 8, 6, 62⟩,
  ⟨684, 164, 8, 8, 74⟩,
  ⟨684, 168, 8, 8, 74⟩,
  ⟨684, 512, 6, 8, 40⟩,
  ⟨684, 516, 6, 10, 58⟩,
  ⟨684, 520, 6, 8, 60⟩,
  ⟨684, 544, 6, 8, 60⟩,
  ⟨684, 548, 6, 8, 68⟩,
  ⟨684, 552, 6, 8, 70⟩,
  ⟨684, 640, 6, 8, 60⟩,
  ⟨684, 644, 4, 10, 68⟩,
  ⟨684, 648, 6, 8, 68⟩,
  ⟨684, 672, 6, 8, 68⟩,
  ⟨684, 676, 6, 10, 66⟩,
  ⟨684, 680, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L9Range683Keys : erdos1011PriceS10A5L9Range683Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range683Domain 683 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range683Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range683Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range683 {R J : Nat}
    (hR : 683 ≤ R ∧ R < 685) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range683Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range683Keys erdos1011PriceS10A5L9Range683Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range683
