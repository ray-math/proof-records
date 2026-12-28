import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range683Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range683Table : List Erdos1011PriceWitness := [
  ⟨683, 1, 8, 6, 54⟩,
  ⟨683, 2, 8, 6, 54⟩,
  ⟨683, 8, 8, 4, 52⟩,
  ⟨683, 9, 8, 6, 86⟩,
  ⟨683, 10, 8, 6, 86⟩,
  ⟨683, 32, 8, 8, 54⟩,
  ⟨683, 33, 8, 8, 88⟩,
  ⟨683, 34, 8, 8, 88⟩,
  ⟨683, 40, 8, 8, 86⟩,
  ⟨683, 41, 8, 8, 106⟩,
  ⟨683, 42, 8, 8, 106⟩,
  ⟨683, 128, 8, 8, 54⟩,
  ⟨683, 129, 8, 8, 88⟩,
  ⟨683, 130, 8, 8, 88⟩,
  ⟨683, 136, 8, 8, 86⟩,
  ⟨683, 137, 8, 8, 106⟩,
  ⟨683, 138, 8, 8, 106⟩,
  ⟨683, 160, 6, 10, 84⟩,
  ⟨683, 161, 6, 10, 98⟩,
  ⟨683, 162, 6, 10, 98⟩,
  ⟨683, 168, 6, 10, 100⟩,
  ⟨683, 169, 6, 10, 102⟩,
  ⟨683, 170, 6, 10, 102⟩,
  ⟨683, 512, 8, 8, 54⟩,
  ⟨683, 513, 8, 8, 88⟩,
  ⟨683, 514, 8, 8, 88⟩,
  ⟨683, 520, 8, 8, 86⟩,
  ⟨683, 521, 8, 8, 106⟩,
  ⟨683, 522, 8, 8, 106⟩,
  ⟨683, 544, 6, 10, 84⟩,
  ⟨683, 545, 6, 10, 98⟩,
  ⟨683, 546, 6, 10, 98⟩,
  ⟨683, 552, 6, 10, 100⟩,
  ⟨683, 553, 6, 10, 102⟩,
  ⟨683, 554, 6, 10, 102⟩,
  ⟨683, 640, 6, 10, 84⟩,
  ⟨683, 641, 6, 10, 98⟩,
  ⟨683, 642, 6, 10, 98⟩,
  ⟨683, 648, 6, 10, 100⟩,
  ⟨683, 649, 6, 10, 102⟩,
  ⟨683, 650, 6, 10, 102⟩,
  ⟨683, 672, 4, 10, 88⟩,
  ⟨683, 673, 4, 10, 84⟩,
  ⟨683, 674, 4, 10, 84⟩,
  ⟨683, 680, 4, 10, 92⟩,
  ⟨683, 681, 4, 10, 80⟩,
  ⟨683, 682, 4, 10, 80⟩,
  ⟨684, 4, 8, 8, 46⟩,
  ⟨684, 8, 8, 8, 46⟩,
  ⟨684, 32, 8, 8, 46⟩,
  ⟨684, 36, 8, 10, 72⟩,
  ⟨684, 40, 8, 10, 72⟩,
  ⟨684, 128, 8, 8, 46⟩,
  ⟨684, 132, 8, 10, 72⟩,
  ⟨684, 136, 8, 10, 72⟩,
  ⟨684, 160, 8, 10, 70⟩,
  ⟨684, 164, 8, 10, 80⟩,
  ⟨684, 168, 8, 10, 80⟩,
  ⟨684, 512, 8, 8, 46⟩,
  ⟨684, 516, 8, 10, 72⟩,
  ⟨684, 520, 8, 10, 72⟩,
  ⟨684, 544, 8, 10, 70⟩,
  ⟨684, 548, 8, 10, 80⟩,
  ⟨684, 552, 8, 10, 80⟩,
  ⟨684, 640, 8, 10, 70⟩,
  ⟨684, 644, 8, 10, 80⟩,
  ⟨684, 648, 8, 10, 80⟩,
  ⟨684, 672, 6, 10, 74⟩,
  ⟨684, 676, 6, 10, 68⟩,
  ⟨684, 680, 6, 10, 68⟩]

theorem erdos1011PriceS10A5L5Range683Keys : erdos1011PriceS10A5L5Range683Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range683Domain 683 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range683Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range683Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range683 {R J : Nat}
    (hR : 683 ≤ R ∧ R < 685) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range683Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range683Keys erdos1011PriceS10A5L5Range683Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range683
