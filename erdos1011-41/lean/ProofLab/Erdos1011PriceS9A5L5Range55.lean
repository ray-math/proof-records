import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range55Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 8, 8, 46⟩,
  ⟨55, 2, 8, 8, 46⟩,
  ⟨55, 4, 8, 6, 46⟩,
  ⟨55, 5, 8, 8, 72⟩,
  ⟨55, 16, 8, 6, 46⟩,
  ⟨55, 18, 8, 8, 72⟩,
  ⟨55, 20, 8, 8, 72⟩,
  ⟨55, 32, 8, 8, 46⟩,
  ⟨55, 33, 8, 10, 70⟩,
  ⟨55, 34, 8, 10, 70⟩,
  ⟨55, 36, 8, 8, 72⟩,
  ⟨55, 37, 6, 10, 80⟩,
  ⟨55, 48, 8, 8, 72⟩,
  ⟨55, 50, 6, 10, 80⟩,
  ⟨55, 52, 8, 10, 82⟩,
  ⟨56, 8, 10, 10, 30⟩,
  ⟨56, 16, 10, 10, 30⟩,
  ⟨56, 32, 10, 10, 30⟩,
  ⟨56, 40, 8, 10, 40⟩,
  ⟨56, 48, 8, 10, 40⟩,
  ⟨57, 1, 10, 8, 40⟩,
  ⟨57, 8, 10, 8, 40⟩,
  ⟨57, 9, 8, 10, 60⟩,
  ⟨57, 16, 10, 10, 40⟩,
  ⟨57, 32, 10, 10, 40⟩,
  ⟨57, 33, 8, 10, 58⟩,
  ⟨57, 40, 8, 10, 58⟩,
  ⟨57, 41, 8, 10, 58⟩,
  ⟨57, 48, 8, 10, 56⟩,
  ⟨58, 2, 10, 6, 38⟩,
  ⟨58, 8, 10, 8, 40⟩,
  ⟨58, 10, 10, 8, 60⟩,
  ⟨58, 16, 10, 8, 40⟩,
  ⟨58, 18, 10, 8, 60⟩,
  ⟨58, 32, 8, 10, 38⟩,
  ⟨58, 34, 8, 10, 56⟩,
  ⟨58, 40, 8, 10, 54⟩,
  ⟨58, 42, 8, 10, 56⟩,
  ⟨58, 48, 8, 10, 54⟩,
  ⟨58, 50, 8, 10, 56⟩,
  ⟨59, 1, 8, 8, 46⟩,
  ⟨59, 2, 8, 6, 46⟩,
  ⟨59, 8, 8, 6, 46⟩,
  ⟨59, 9, 8, 8, 72⟩,
  ⟨59, 10, 8, 8, 72⟩,
  ⟨59, 16, 8, 8, 46⟩,
  ⟨59, 18, 8, 8, 72⟩,
  ⟨59, 32, 8, 8, 46⟩,
  ⟨59, 33, 8, 10, 70⟩,
  ⟨59, 34, 8, 8, 72⟩,
  ⟨59, 40, 8, 8, 72⟩,
  ⟨59, 41, 6, 10, 80⟩,
  ⟨59, 42, 8, 10, 82⟩,
  ⟨59, 48, 8, 10, 70⟩,
  ⟨59, 50, 6, 10, 80⟩,
  ⟨60, 4, 10, 8, 40⟩,
  ⟨60, 8, 10, 10, 40⟩,
  ⟨60, 16, 10, 8, 40⟩,
  ⟨60, 20, 8, 10, 60⟩,
  ⟨60, 32, 10, 10, 40⟩,
  ⟨60, 36, 8, 10, 58⟩,
  ⟨60, 40, 8, 10, 56⟩,
  ⟨60, 48, 8, 10, 58⟩,
  ⟨60, 52, 8, 10, 58⟩,
  ⟨61, 1, 8, 6, 46⟩,
  ⟨61, 4, 8, 6, 46⟩,
  ⟨61, 5, 8, 8, 72⟩,
  ⟨61, 8, 8, 8, 46⟩,
  ⟨61, 9, 8, 8, 72⟩,
  ⟨61, 16, 8, 8, 46⟩,
  ⟨61, 20, 8, 8, 72⟩,
  ⟨61, 32, 8, 8, 46⟩,
  ⟨61, 33, 8, 8, 72⟩,
  ⟨61, 36, 8, 8, 72⟩,
  ⟨61, 37, 8, 10, 82⟩,
  ⟨61, 40, 8, 10, 70⟩,
  ⟨61, 41, 6, 10, 80⟩,
  ⟨61, 48, 8, 10, 70⟩,
  ⟨61, 52, 6, 10, 80⟩]

theorem erdos1011PriceS9A5L5Range55Keys : erdos1011PriceS9A5L5Range55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range55Domain 55 7 := by decide +kernel

theorem erdos1011PriceS9A5L5Range55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range55Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range55Keys erdos1011PriceS9A5L5Range55Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range55
