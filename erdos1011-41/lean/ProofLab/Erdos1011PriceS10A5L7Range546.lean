import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range546Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range546Table : List Erdos1011PriceWitness := [
  ⟨546, 2, 10, 10, 30⟩,
  ⟨546, 32, 10, 10, 30⟩,
  ⟨546, 34, 10, 10, 40⟩,
  ⟨546, 512, 10, 10, 30⟩,
  ⟨546, 514, 8, 10, 40⟩,
  ⟨546, 544, 8, 10, 40⟩,
  ⟨546, 546, 0, 10, 30⟩,
  ⟨547, 1, 10, 8, 40⟩,
  ⟨547, 2, 10, 10, 40⟩,
  ⟨547, 32, 10, 8, 38⟩,
  ⟨547, 33, 10, 10, 60⟩,
  ⟨547, 34, 10, 10, 60⟩,
  ⟨547, 512, 8, 10, 40⟩,
  ⟨547, 513, 8, 10, 56⟩,
  ⟨547, 514, 8, 10, 54⟩,
  ⟨547, 544, 8, 10, 58⟩,
  ⟨547, 545, 8, 10, 58⟩,
  ⟨547, 546, 8, 10, 56⟩,
  ⟨548, 4, 10, 10, 30⟩,
  ⟨548, 32, 10, 10, 30⟩,
  ⟨548, 36, 10, 10, 40⟩,
  ⟨548, 512, 10, 10, 30⟩,
  ⟨548, 516, 8, 10, 40⟩,
  ⟨548, 544, 8, 10, 40⟩,
  ⟨548, 548, 0, 10, 30⟩,
  ⟨549, 1, 10, 8, 38⟩,
  ⟨549, 4, 10, 8, 40⟩,
  ⟨549, 5, 10, 8, 60⟩,
  ⟨549, 32, 10, 8, 40⟩,
  ⟨549, 33, 10, 8, 60⟩,
  ⟨549, 36, 10, 8, 60⟩,
  ⟨549, 37, 10, 10, 60⟩,
  ⟨549, 512, 8, 10, 38⟩,
  ⟨549, 513, 8, 10, 56⟩,
  ⟨549, 516, 8, 10, 54⟩,
  ⟨549, 517, 8, 10, 56⟩,
  ⟨549, 544, 8, 10, 54⟩,
  ⟨549, 545, 8, 10, 56⟩,
  ⟨549, 548, 6, 10, 52⟩,
  ⟨549, 549, 0, 10, 40⟩,
  ⟨550, 2, 10, 10, 40⟩,
  ⟨550, 4, 10, 10, 40⟩,
  ⟨550, 32, 10, 8, 40⟩,
  ⟨550, 34, 10, 10, 60⟩,
  ⟨550, 36, 10, 10, 60⟩,
  ⟨550, 512, 10, 10, 40⟩,
  ⟨550, 514, 8, 10, 58⟩,
  ⟨550, 516, 8, 10, 58⟩,
  ⟨550, 544, 8, 10, 60⟩,
  ⟨550, 546, 8, 10, 58⟩,
  ⟨550, 548, 8, 10, 58⟩,
  ⟨551, 1, 10, 8, 48⟩,
  ⟨551, 2, 8, 10, 48⟩,
  ⟨551, 4, 8, 8, 50⟩,
  ⟨551, 5, 8, 8, 76⟩,
  ⟨551, 32, 10, 6, 48⟩,
  ⟨551, 33, 8, 8, 76⟩,
  ⟨551, 34, 8, 10, 74⟩,
  ⟨551, 36, 8, 8, 74⟩,
  ⟨551, 37, 8, 10, 86⟩,
  ⟨551, 512, 8, 10, 48⟩,
  ⟨551, 513, 8, 10, 74⟩,
  ⟨551, 514, 8, 10, 70⟩,
  ⟨551, 516, 8, 10, 72⟩,
  ⟨551, 517, 8, 10, 82⟩,
  ⟨551, 544, 8, 10, 74⟩,
  ⟨551, 545, 8, 10, 84⟩,
  ⟨551, 546, 8, 10, 80⟩,
  ⟨551, 548, 8, 10, 82⟩,
  ⟨551, 549, 8, 10, 76⟩,
  ⟨552, 8, 10, 8, 30⟩,
  ⟨552, 32, 10, 8, 30⟩,
  ⟨552, 40, 10, 10, 40⟩,
  ⟨552, 512, 8, 10, 30⟩,
  ⟨552, 520, 8, 10, 38⟩,
  ⟨552, 544, 8, 10, 38⟩,
  ⟨552, 552, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L7Range546Keys : erdos1011PriceS10A5L7Range546Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range546Domain 546 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range546Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range546Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range546 {R J : Nat}
    (hR : 546 ≤ R ∧ R < 553) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range546Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range546Keys erdos1011PriceS10A5L7Range546Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range546
