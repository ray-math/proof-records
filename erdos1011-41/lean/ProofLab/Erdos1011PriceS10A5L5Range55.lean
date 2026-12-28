import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range55Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 10, 10, 50⟩,
  ⟨55, 2, 10, 10, 50⟩,
  ⟨55, 4, 10, 8, 50⟩,
  ⟨55, 5, 10, 10, 80⟩,
  ⟨55, 16, 10, 8, 50⟩,
  ⟨55, 18, 10, 10, 80⟩,
  ⟨55, 20, 10, 10, 80⟩,
  ⟨55, 32, 10, 10, 50⟩,
  ⟨55, 33, 10, 10, 80⟩,
  ⟨55, 34, 10, 10, 80⟩,
  ⟨55, 36, 10, 10, 80⟩,
  ⟨55, 37, 8, 10, 90⟩,
  ⟨55, 48, 10, 10, 80⟩,
  ⟨55, 50, 8, 10, 90⟩,
  ⟨55, 52, 10, 10, 90⟩,
  ⟨56, 8, 10, 10, 30⟩,
  ⟨56, 16, 10, 10, 30⟩,
  ⟨56, 32, 10, 10, 30⟩,
  ⟨56, 40, 10, 10, 40⟩,
  ⟨56, 48, 10, 10, 40⟩,
  ⟨57, 1, 10, 10, 40⟩,
  ⟨57, 8, 10, 10, 40⟩,
  ⟨57, 9, 10, 10, 60⟩,
  ⟨57, 16, 10, 10, 40⟩,
  ⟨57, 32, 10, 10, 40⟩,
  ⟨57, 33, 10, 10, 60⟩,
  ⟨57, 40, 10, 10, 60⟩,
  ⟨57, 41, 10, 10, 60⟩,
  ⟨57, 48, 10, 10, 60⟩,
  ⟨58, 2, 10, 8, 40⟩,
  ⟨58, 8, 10, 10, 40⟩,
  ⟨58, 10, 10, 10, 60⟩,
  ⟨58, 16, 10, 10, 40⟩,
  ⟨58, 18, 10, 10, 60⟩,
  ⟨58, 32, 10, 10, 40⟩,
  ⟨58, 34, 10, 10, 60⟩,
  ⟨58, 40, 10, 10, 60⟩,
  ⟨58, 42, 10, 10, 60⟩,
  ⟨58, 48, 10, 10, 60⟩,
  ⟨58, 50, 10, 10, 60⟩,
  ⟨59, 1, 10, 10, 50⟩,
  ⟨59, 2, 10, 8, 50⟩,
  ⟨59, 8, 10, 8, 50⟩,
  ⟨59, 9, 10, 10, 80⟩,
  ⟨59, 10, 10, 10, 80⟩,
  ⟨59, 16, 10, 10, 50⟩,
  ⟨59, 18, 10, 10, 80⟩,
  ⟨59, 32, 10, 10, 50⟩,
  ⟨59, 33, 10, 10, 80⟩,
  ⟨59, 34, 10, 10, 80⟩,
  ⟨59, 40, 10, 10, 80⟩,
  ⟨59, 41, 8, 10, 90⟩,
  ⟨59, 42, 10, 10, 90⟩,
  ⟨59, 48, 10, 10, 80⟩,
  ⟨59, 50, 8, 10, 90⟩,
  ⟨60, 4, 10, 10, 40⟩,
  ⟨60, 8, 10, 10, 40⟩,
  ⟨60, 16, 10, 10, 40⟩,
  ⟨60, 20, 10, 10, 60⟩,
  ⟨60, 32, 10, 10, 40⟩,
  ⟨60, 36, 10, 10, 60⟩,
  ⟨60, 40, 10, 10, 60⟩,
  ⟨60, 48, 10, 10, 60⟩,
  ⟨60, 52, 10, 10, 60⟩,
  ⟨61, 1, 10, 8, 50⟩,
  ⟨61, 4, 10, 8, 50⟩,
  ⟨61, 5, 10, 10, 80⟩,
  ⟨61, 8, 10, 10, 50⟩,
  ⟨61, 9, 10, 10, 80⟩,
  ⟨61, 16, 10, 10, 50⟩,
  ⟨61, 20, 10, 10, 80⟩,
  ⟨61, 32, 10, 10, 50⟩,
  ⟨61, 33, 10, 10, 80⟩,
  ⟨61, 36, 10, 10, 80⟩,
  ⟨61, 37, 10, 10, 90⟩,
  ⟨61, 40, 10, 10, 80⟩,
  ⟨61, 41, 8, 10, 90⟩,
  ⟨61, 48, 10, 10, 80⟩,
  ⟨61, 52, 8, 10, 90⟩]

theorem erdos1011PriceS10A5L5Range55Keys : erdos1011PriceS10A5L5Range55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range55Domain 55 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range55Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range55Keys erdos1011PriceS10A5L5Range55Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range55
