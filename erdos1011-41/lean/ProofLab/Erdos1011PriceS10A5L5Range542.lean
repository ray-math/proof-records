import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range542Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range542Table : List Erdos1011PriceWitness := [
  ⟨542, 2, 10, 8, 50⟩,
  ⟨542, 4, 10, 10, 50⟩,
  ⟨542, 8, 10, 10, 50⟩,
  ⟨542, 10, 10, 10, 80⟩,
  ⟨542, 16, 10, 8, 50⟩,
  ⟨542, 18, 10, 10, 80⟩,
  ⟨542, 20, 10, 10, 80⟩,
  ⟨542, 512, 10, 10, 50⟩,
  ⟨542, 514, 10, 10, 80⟩,
  ⟨542, 516, 10, 10, 80⟩,
  ⟨542, 520, 10, 10, 80⟩,
  ⟨542, 522, 8, 10, 90⟩,
  ⟨542, 528, 10, 10, 80⟩,
  ⟨542, 530, 10, 10, 90⟩,
  ⟨542, 532, 8, 10, 90⟩,
  ⟨543, 1, 8, 8, 60⟩,
  ⟨543, 2, 8, 8, 60⟩,
  ⟨543, 4, 8, 8, 60⟩,
  ⟨543, 5, 8, 10, 92⟩,
  ⟨543, 8, 8, 8, 60⟩,
  ⟨543, 9, 8, 10, 92⟩,
  ⟨543, 10, 8, 10, 92⟩,
  ⟨543, 16, 8, 8, 60⟩,
  ⟨543, 18, 8, 10, 92⟩,
  ⟨543, 20, 8, 10, 92⟩,
  ⟨543, 512, 8, 8, 60⟩,
  ⟨543, 513, 8, 10, 92⟩,
  ⟨543, 514, 8, 10, 92⟩,
  ⟨543, 516, 8, 10, 92⟩,
  ⟨543, 517, 8, 10, 108⟩,
  ⟨543, 520, 8, 10, 92⟩,
  ⟨543, 521, 8, 10, 108⟩,
  ⟨543, 522, 8, 10, 108⟩,
  ⟨543, 528, 8, 10, 92⟩,
  ⟨543, 530, 8, 10, 108⟩,
  ⟨543, 532, 8, 10, 108⟩,
  ⟨544, 32, 10, 10, 20⟩,
  ⟨544, 512, 10, 10, 20⟩,
  ⟨544, 544, 0, 10, 20⟩,
  ⟨545, 1, 10, 10, 30⟩,
  ⟨545, 32, 10, 10, 30⟩,
  ⟨545, 33, 10, 10, 40⟩,
  ⟨545, 512, 10, 10, 30⟩,
  ⟨545, 513, 10, 10, 40⟩,
  ⟨545, 544, 8, 10, 40⟩,
  ⟨545, 545, 0, 10, 30⟩,
  ⟨546, 2, 10, 10, 30⟩,
  ⟨546, 32, 10, 10, 30⟩,
  ⟨546, 34, 10, 10, 40⟩,
  ⟨546, 512, 10, 10, 30⟩,
  ⟨546, 514, 10, 10, 40⟩,
  ⟨546, 544, 8, 10, 40⟩,
  ⟨546, 546, 0, 10, 30⟩,
  ⟨547, 1, 10, 10, 40⟩,
  ⟨547, 2, 10, 10, 40⟩,
  ⟨547, 32, 10, 10, 40⟩,
  ⟨547, 33, 10, 10, 60⟩,
  ⟨547, 34, 10, 10, 60⟩,
  ⟨547, 512, 10, 10, 40⟩,
  ⟨547, 513, 10, 10, 60⟩,
  ⟨547, 514, 10, 10, 60⟩,
  ⟨547, 544, 8, 10, 60⟩,
  ⟨547, 545, 8, 10, 58⟩,
  ⟨547, 546, 8, 10, 58⟩,
  ⟨548, 4, 10, 10, 30⟩,
  ⟨548, 32, 10, 10, 30⟩,
  ⟨548, 36, 10, 10, 40⟩,
  ⟨548, 512, 10, 10, 30⟩,
  ⟨548, 516, 10, 10, 40⟩,
  ⟨548, 544, 8, 10, 40⟩,
  ⟨548, 548, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range542Keys : erdos1011PriceS10A5L5Range542Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range542Domain 542 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range542Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range542Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range542 {R J : Nat}
    (hR : 542 ≤ R ∧ R < 549) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range542Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range542Keys erdos1011PriceS10A5L5Range542Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range542
