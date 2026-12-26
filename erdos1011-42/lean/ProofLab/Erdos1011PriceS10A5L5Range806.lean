import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range806Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range806Table : List Erdos1011PriceWitness := [
  ⟨806, 2, 8, 8, 46⟩,
  ⟨806, 4, 8, 8, 46⟩,
  ⟨806, 32, 8, 8, 46⟩,
  ⟨806, 34, 8, 10, 72⟩,
  ⟨806, 36, 8, 10, 72⟩,
  ⟨806, 256, 8, 8, 46⟩,
  ⟨806, 258, 8, 10, 72⟩,
  ⟨806, 260, 8, 10, 72⟩,
  ⟨806, 288, 8, 10, 70⟩,
  ⟨806, 290, 8, 10, 80⟩,
  ⟨806, 292, 8, 10, 80⟩,
  ⟨806, 512, 8, 8, 46⟩,
  ⟨806, 514, 8, 10, 72⟩,
  ⟨806, 516, 8, 10, 72⟩,
  ⟨806, 544, 8, 10, 70⟩,
  ⟨806, 546, 8, 10, 80⟩,
  ⟨806, 548, 8, 10, 80⟩,
  ⟨806, 768, 8, 10, 70⟩,
  ⟨806, 770, 8, 10, 80⟩,
  ⟨806, 772, 8, 10, 80⟩,
  ⟨806, 800, 6, 10, 74⟩,
  ⟨806, 802, 6, 10, 68⟩,
  ⟨806, 804, 6, 10, 68⟩,
  ⟨807, 1, 8, 6, 48⟩,
  ⟨807, 2, 8, 8, 48⟩,
  ⟨807, 4, 8, 6, 48⟩,
  ⟨807, 5, 6, 8, 80⟩,
  ⟨807, 32, 8, 8, 48⟩,
  ⟨807, 33, 6, 8, 80⟩,
  ⟨807, 34, 6, 8, 80⟩,
  ⟨807, 36, 6, 8, 80⟩,
  ⟨807, 37, 6, 8, 96⟩,
  ⟨807, 256, 8, 8, 48⟩,
  ⟨807, 257, 6, 8, 80⟩,
  ⟨807, 258, 6, 8, 80⟩,
  ⟨807, 260, 6, 8, 80⟩,
  ⟨807, 261, 6, 8, 96⟩,
  ⟨807, 288, 6, 8, 80⟩,
  ⟨807, 289, 6, 10, 94⟩,
  ⟨807, 290, 6, 10, 92⟩,
  ⟨807, 292, 6, 10, 94⟩,
  ⟨807, 293, 6, 10, 96⟩,
  ⟨807, 512, 8, 8, 48⟩,
  ⟨807, 513, 6, 8, 80⟩,
  ⟨807, 514, 6, 8, 80⟩,
  ⟨807, 516, 6, 8, 80⟩,
  ⟨807, 517, 6, 8, 96⟩,
  ⟨807, 544, 6, 8, 80⟩,
  ⟨807, 545, 6, 10, 94⟩,
  ⟨807, 546, 6, 10, 92⟩,
  ⟨807, 548, 6, 10, 94⟩,
  ⟨807, 549, 6, 10, 96⟩,
  ⟨807, 768, 6, 8, 80⟩,
  ⟨807, 769, 6, 10, 94⟩,
  ⟨807, 770, 6, 10, 92⟩,
  ⟨807, 772, 6, 10, 94⟩,
  ⟨807, 773, 6, 10, 96⟩,
  ⟨807, 800, 6, 10, 92⟩,
  ⟨807, 801, 6, 10, 94⟩,
  ⟨807, 802, 4, 10, 92⟩,
  ⟨807, 804, 6, 10, 94⟩,
  ⟨807, 805, 6, 10, 84⟩,
  ⟨808, 8, 10, 8, 38⟩,
  ⟨808, 32, 10, 10, 40⟩,
  ⟨808, 40, 10, 10, 60⟩,
  ⟨808, 256, 10, 10, 40⟩,
  ⟨808, 264, 10, 10, 60⟩,
  ⟨808, 288, 8, 10, 58⟩,
  ⟨808, 296, 8, 10, 60⟩,
  ⟨808, 512, 10, 10, 40⟩,
  ⟨808, 520, 10, 10, 60⟩,
  ⟨808, 544, 8, 10, 58⟩,
  ⟨808, 552, 8, 10, 60⟩,
  ⟨808, 768, 8, 10, 58⟩,
  ⟨808, 776, 8, 10, 60⟩,
  ⟨808, 800, 6, 10, 52⟩,
  ⟨808, 808, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range806Keys : erdos1011PriceS10A5L5Range806Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range806Domain 806 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range806Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range806Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range806 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 809) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range806Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range806Keys erdos1011PriceS10A5L5Range806Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range806
