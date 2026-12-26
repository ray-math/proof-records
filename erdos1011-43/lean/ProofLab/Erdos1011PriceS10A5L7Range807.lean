import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range807Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range807Table : List Erdos1011PriceWitness := [
  ⟨807, 1, 8, 6, 46⟩,
  ⟨807, 2, 6, 8, 48⟩,
  ⟨807, 4, 8, 6, 48⟩,
  ⟨807, 5, 6, 6, 76⟩,
  ⟨807, 32, 8, 4, 46⟩,
  ⟨807, 33, 6, 6, 76⟩,
  ⟨807, 34, 6, 8, 74⟩,
  ⟨807, 36, 6, 6, 74⟩,
  ⟨807, 37, 6, 8, 90⟩,
  ⟨807, 256, 6, 8, 48⟩,
  ⟨807, 257, 6, 8, 74⟩,
  ⟨807, 258, 6, 8, 74⟩,
  ⟨807, 260, 6, 8, 74⟩,
  ⟨807, 261, 6, 8, 90⟩,
  ⟨807, 288, 6, 8, 74⟩,
  ⟨807, 289, 6, 8, 90⟩,
  ⟨807, 290, 6, 8, 90⟩,
  ⟨807, 292, 6, 8, 88⟩,
  ⟨807, 293, 6, 8, 96⟩,
  ⟨807, 512, 6, 8, 48⟩,
  ⟨807, 513, 6, 8, 74⟩,
  ⟨807, 514, 6, 8, 74⟩,
  ⟨807, 516, 6, 8, 74⟩,
  ⟨807, 517, 6, 8, 90⟩,
  ⟨807, 544, 6, 8, 74⟩,
  ⟨807, 545, 6, 8, 90⟩,
  ⟨807, 546, 6, 8, 90⟩,
  ⟨807, 548, 6, 8, 88⟩,
  ⟨807, 549, 6, 8, 96⟩,
  ⟨807, 768, 6, 8, 74⟩,
  ⟨807, 769, 6, 10, 90⟩,
  ⟨807, 770, 4, 10, 82⟩,
  ⟨807, 772, 6, 10, 88⟩,
  ⟨807, 773, 4, 10, 92⟩,
  ⟨807, 800, 6, 8, 90⟩,
  ⟨807, 801, 6, 10, 94⟩,
  ⟨807, 802, 4, 10, 86⟩,
  ⟨807, 804, 6, 10, 92⟩,
  ⟨807, 805, 6, 10, 84⟩,
  ⟨808, 8, 10, 6, 38⟩,
  ⟨808, 32, 10, 6, 38⟩,
  ⟨808, 40, 10, 8, 56⟩,
  ⟨808, 256, 8, 10, 40⟩,
  ⟨808, 264, 8, 10, 58⟩,
  ⟨808, 288, 8, 10, 58⟩,
  ⟨808, 296, 8, 10, 60⟩,
  ⟨808, 512, 8, 10, 40⟩,
  ⟨808, 520, 8, 10, 58⟩,
  ⟨808, 544, 8, 10, 58⟩,
  ⟨808, 552, 8, 10, 60⟩,
  ⟨808, 768, 6, 10, 48⟩,
  ⟨808, 776, 6, 10, 50⟩,
  ⟨808, 800, 6, 10, 50⟩,
  ⟨808, 808, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L7Range807Keys : erdos1011PriceS10A5L7Range807Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range807Domain 807 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range807Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range807Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range807 {R J : Nat}
    (hR : 807 ≤ R ∧ R < 809) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range807Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range807Keys erdos1011PriceS10A5L7Range807Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range807
