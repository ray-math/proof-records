import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange55Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 8, 8, 46⟩,
  ⟨55, 2, 8, 8, 46⟩,
  ⟨55, 4, 8, 6, 46⟩,
  ⟨55, 5, 8, 8, 72⟩,
  ⟨55, 16, 8, 6, 46⟩,
  ⟨55, 18, 8, 8, 72⟩,
  ⟨55, 20, 8, 8, 72⟩,
  ⟨55, 32, 8, 8, 46⟩,
  ⟨55, 33, 8, 10, 72⟩,
  ⟨55, 34, 8, 10, 72⟩,
  ⟨55, 36, 8, 8, 72⟩,
  ⟨55, 37, 6, 10, 84⟩,
  ⟨55, 48, 8, 8, 72⟩,
  ⟨55, 50, 6, 10, 84⟩,
  ⟨55, 52, 8, 10, 84⟩,
  ⟨56, 8, 10, 10, 32⟩,
  ⟨56, 16, 10, 10, 32⟩,
  ⟨56, 32, 10, 10, 32⟩,
  ⟨56, 40, 8, 12, 44⟩,
  ⟨56, 48, 8, 12, 44⟩,
  ⟨57, 1, 10, 8, 40⟩,
  ⟨57, 8, 10, 8, 40⟩,
  ⟨57, 9, 8, 10, 60⟩,
  ⟨57, 16, 10, 10, 40⟩,
  ⟨57, 32, 10, 10, 40⟩,
  ⟨57, 33, 8, 10, 60⟩,
  ⟨57, 40, 8, 10, 60⟩,
  ⟨57, 41, 8, 10, 64⟩,
  ⟨57, 48, 8, 10, 60⟩,
  ⟨58, 2, 10, 6, 40⟩,
  ⟨58, 8, 10, 8, 42⟩,
  ⟨58, 10, 10, 8, 62⟩,
  ⟨58, 16, 10, 8, 42⟩,
  ⟨58, 18, 10, 8, 62⟩,
  ⟨58, 32, 8, 10, 40⟩,
  ⟨58, 34, 8, 10, 58⟩,
  ⟨58, 40, 8, 10, 58⟩,
  ⟨58, 42, 8, 10, 62⟩,
  ⟨58, 48, 8, 10, 58⟩,
  ⟨58, 50, 8, 10, 62⟩,
  ⟨59, 1, 8, 8, 46⟩,
  ⟨59, 2, 8, 6, 46⟩,
  ⟨59, 8, 8, 6, 46⟩,
  ⟨59, 9, 8, 8, 72⟩,
  ⟨59, 10, 8, 8, 72⟩,
  ⟨59, 16, 8, 8, 46⟩,
  ⟨59, 18, 8, 8, 72⟩,
  ⟨59, 32, 8, 8, 46⟩,
  ⟨59, 33, 8, 10, 72⟩,
  ⟨59, 34, 8, 8, 72⟩,
  ⟨59, 40, 8, 8, 72⟩,
  ⟨59, 41, 6, 10, 84⟩,
  ⟨59, 42, 8, 10, 84⟩,
  ⟨59, 48, 8, 10, 72⟩,
  ⟨59, 50, 6, 10, 84⟩,
  ⟨60, 4, 10, 8, 40⟩,
  ⟨60, 8, 10, 10, 40⟩,
  ⟨60, 16, 10, 8, 40⟩,
  ⟨60, 20, 8, 10, 60⟩,
  ⟨60, 32, 10, 10, 40⟩,
  ⟨60, 36, 8, 10, 60⟩,
  ⟨60, 40, 8, 10, 60⟩,
  ⟨60, 48, 8, 10, 60⟩,
  ⟨60, 52, 8, 10, 64⟩,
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
  ⟨61, 37, 8, 10, 84⟩,
  ⟨61, 40, 8, 10, 72⟩,
  ⟨61, 41, 6, 10, 84⟩,
  ⟨61, 48, 8, 10, 72⟩,
  ⟨61, 52, 6, 10, 84⟩]

theorem erdos1011PriceS9A6L5EdgeRange55Keys : erdos1011PriceS9A6L5EdgeRange55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange55Domain 55 7 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange55Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange55Keys erdos1011PriceS9A6L5EdgeRange55Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange55
