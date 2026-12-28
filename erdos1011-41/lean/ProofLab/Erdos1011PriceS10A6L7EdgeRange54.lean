import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange54Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange54Table : List Erdos1011PriceWitness := [
  ⟨54, 2, 10, 10, 44⟩,
  ⟨54, 4, 10, 10, 44⟩,
  ⟨54, 16, 10, 10, 44⟩,
  ⟨54, 18, 10, 10, 66⟩,
  ⟨54, 20, 10, 10, 68⟩,
  ⟨54, 32, 10, 10, 44⟩,
  ⟨54, 34, 8, 12, 64⟩,
  ⟨54, 36, 10, 10, 66⟩,
  ⟨55, 1, 10, 8, 52⟩,
  ⟨55, 2, 8, 10, 52⟩,
  ⟨55, 4, 10, 8, 52⟩,
  ⟨55, 5, 10, 10, 82⟩,
  ⟨55, 16, 10, 8, 52⟩,
  ⟨55, 17, 10, 10, 82⟩,
  ⟨55, 18, 8, 10, 78⟩,
  ⟨55, 20, 10, 10, 84⟩,
  ⟨55, 21, 10, 10, 96⟩,
  ⟨55, 32, 10, 8, 52⟩,
  ⟨55, 33, 10, 10, 84⟩,
  ⟨55, 34, 8, 10, 78⟩,
  ⟨55, 36, 10, 10, 82⟩,
  ⟨55, 37, 10, 10, 96⟩,
  ⟨56, 8, 10, 10, 40⟩,
  ⟨56, 16, 10, 12, 36⟩,
  ⟨56, 32, 10, 10, 40⟩,
  ⟨56, 40, 10, 12, 50⟩,
  ⟨57, 1, 10, 8, 46⟩,
  ⟨57, 8, 10, 10, 46⟩,
  ⟨57, 9, 10, 10, 66⟩,
  ⟨57, 16, 10, 12, 44⟩,
  ⟨57, 17, 10, 12, 66⟩,
  ⟨57, 32, 10, 10, 46⟩,
  ⟨57, 33, 10, 10, 68⟩,
  ⟨57, 40, 10, 10, 68⟩,
  ⟨57, 41, 10, 12, 70⟩,
  ⟨58, 2, 10, 8, 46⟩,
  ⟨58, 8, 10, 10, 46⟩,
  ⟨58, 10, 10, 10, 68⟩,
  ⟨58, 16, 10, 12, 44⟩,
  ⟨58, 18, 10, 12, 66⟩,
  ⟨58, 32, 10, 10, 46⟩,
  ⟨58, 34, 10, 10, 66⟩,
  ⟨58, 40, 10, 10, 68⟩,
  ⟨58, 42, 10, 12, 70⟩,
  ⟨59, 1, 10, 8, 52⟩,
  ⟨59, 2, 10, 8, 52⟩,
  ⟨59, 8, 10, 8, 52⟩,
  ⟨59, 9, 10, 10, 82⟩,
  ⟨59, 10, 10, 10, 84⟩,
  ⟨59, 16, 8, 10, 52⟩,
  ⟨59, 17, 8, 10, 78⟩,
  ⟨59, 18, 8, 10, 78⟩,
  ⟨59, 32, 10, 8, 52⟩,
  ⟨59, 33, 10, 10, 84⟩,
  ⟨59, 34, 10, 10, 82⟩,
  ⟨59, 40, 10, 10, 82⟩,
  ⟨59, 41, 10, 10, 96⟩,
  ⟨59, 42, 10, 10, 96⟩,
  ⟨60, 4, 10, 10, 44⟩,
  ⟨60, 8, 10, 10, 44⟩,
  ⟨60, 16, 10, 10, 44⟩,
  ⟨60, 20, 10, 12, 66⟩,
  ⟨60, 32, 10, 10, 44⟩,
  ⟨60, 36, 10, 10, 66⟩,
  ⟨60, 40, 10, 12, 66⟩,
  ⟨61, 1, 10, 6, 52⟩,
  ⟨61, 4, 10, 8, 54⟩,
  ⟨61, 5, 10, 8, 84⟩,
  ⟨61, 8, 10, 10, 54⟩,
  ⟨61, 9, 10, 10, 84⟩,
  ⟨61, 16, 10, 10, 54⟩,
  ⟨61, 17, 10, 10, 84⟩,
  ⟨61, 20, 10, 10, 86⟩,
  ⟨61, 21, 10, 10, 98⟩,
  ⟨61, 32, 10, 8, 54⟩,
  ⟨61, 33, 10, 8, 84⟩,
  ⟨61, 36, 10, 10, 84⟩,
  ⟨61, 37, 10, 10, 96⟩,
  ⟨61, 40, 10, 10, 86⟩,
  ⟨61, 41, 10, 10, 98⟩]

theorem erdos1011PriceS10A6L7EdgeRange54Keys : erdos1011PriceS10A6L7EdgeRange54Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange54Domain 54 8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange54Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange54Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange54 {R J : Nat}
    (hR : 54 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange54Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange54Keys erdos1011PriceS10A6L7EdgeRange54Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange54
