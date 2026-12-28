import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange55Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange55Table : List Erdos1011PriceWitness := [
  ⟨55, 1, 10, 10, 56⟩,
  ⟨55, 2, 10, 10, 56⟩,
  ⟨55, 4, 10, 8, 56⟩,
  ⟨55, 5, 10, 10, 88⟩,
  ⟨55, 16, 10, 8, 56⟩,
  ⟨55, 18, 10, 10, 88⟩,
  ⟨55, 20, 10, 10, 88⟩,
  ⟨55, 32, 10, 10, 56⟩,
  ⟨55, 33, 10, 12, 88⟩,
  ⟨55, 34, 10, 12, 88⟩,
  ⟨55, 36, 10, 10, 88⟩,
  ⟨55, 37, 10, 12, 102⟩,
  ⟨55, 48, 10, 10, 88⟩,
  ⟨55, 50, 10, 12, 102⟩,
  ⟨55, 52, 10, 12, 102⟩,
  ⟨56, 8, 10, 12, 54⟩,
  ⟨56, 16, 10, 12, 54⟩,
  ⟨56, 32, 10, 12, 42⟩,
  ⟨56, 40, 10, 14, 52⟩,
  ⟨56, 48, 10, 14, 52⟩,
  ⟨57, 1, 10, 10, 52⟩,
  ⟨57, 8, 10, 10, 52⟩,
  ⟨57, 9, 10, 12, 72⟩,
  ⟨57, 16, 10, 12, 50⟩,
  ⟨57, 32, 10, 12, 50⟩,
  ⟨57, 33, 10, 12, 72⟩,
  ⟨57, 40, 10, 12, 72⟩,
  ⟨57, 41, 10, 12, 76⟩,
  ⟨57, 48, 10, 12, 72⟩,
  ⟨58, 2, 10, 8, 60⟩,
  ⟨58, 8, 10, 10, 60⟩,
  ⟨58, 10, 10, 10, 82⟩,
  ⟨58, 16, 10, 10, 60⟩,
  ⟨58, 18, 10, 10, 82⟩,
  ⟨58, 32, 10, 12, 48⟩,
  ⟨58, 34, 10, 12, 70⟩,
  ⟨58, 40, 10, 12, 70⟩,
  ⟨58, 42, 10, 12, 74⟩,
  ⟨58, 48, 10, 12, 70⟩,
  ⟨58, 50, 10, 12, 74⟩,
  ⟨59, 1, 10, 10, 56⟩,
  ⟨59, 2, 10, 8, 56⟩,
  ⟨59, 8, 10, 8, 56⟩,
  ⟨59, 9, 10, 10, 88⟩,
  ⟨59, 10, 10, 10, 88⟩,
  ⟨59, 16, 10, 10, 56⟩,
  ⟨59, 18, 10, 10, 88⟩,
  ⟨59, 32, 10, 10, 56⟩,
  ⟨59, 33, 10, 12, 88⟩,
  ⟨59, 34, 10, 10, 88⟩,
  ⟨59, 40, 10, 10, 88⟩,
  ⟨59, 41, 10, 12, 102⟩,
  ⟨59, 42, 10, 12, 102⟩,
  ⟨59, 48, 10, 12, 88⟩,
  ⟨59, 50, 10, 12, 102⟩,
  ⟨60, 4, 10, 10, 52⟩,
  ⟨60, 8, 10, 12, 50⟩,
  ⟨60, 16, 10, 10, 52⟩,
  ⟨60, 20, 10, 12, 72⟩,
  ⟨60, 32, 10, 12, 50⟩,
  ⟨60, 36, 10, 12, 72⟩,
  ⟨60, 40, 10, 12, 72⟩,
  ⟨60, 48, 10, 12, 72⟩,
  ⟨60, 52, 10, 12, 76⟩,
  ⟨61, 1, 10, 8, 56⟩,
  ⟨61, 4, 10, 8, 56⟩,
  ⟨61, 5, 10, 10, 88⟩,
  ⟨61, 8, 10, 10, 56⟩,
  ⟨61, 9, 10, 10, 88⟩,
  ⟨61, 16, 10, 10, 56⟩,
  ⟨61, 20, 10, 10, 88⟩,
  ⟨61, 32, 10, 10, 56⟩,
  ⟨61, 33, 10, 10, 88⟩,
  ⟨61, 36, 10, 10, 88⟩,
  ⟨61, 37, 10, 12, 102⟩,
  ⟨61, 40, 10, 12, 88⟩,
  ⟨61, 41, 10, 12, 102⟩,
  ⟨61, 48, 10, 12, 88⟩,
  ⟨61, 52, 10, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange55Keys : erdos1011PriceS10A7L5EdgeRange55Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange55Domain 55 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange55Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange55Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange55 {R J : Nat}
    (hR : 55 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange55Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange55Keys erdos1011PriceS10A7L5EdgeRange55Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange55
