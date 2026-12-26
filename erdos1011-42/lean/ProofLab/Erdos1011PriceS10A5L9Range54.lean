import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range54Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range54Table : List Erdos1011PriceWitness := [
  ⟨54, 2, 8, 8, 36⟩,
  ⟨54, 4, 8, 8, 36⟩,
  ⟨54, 16, 8, 8, 36⟩,
  ⟨54, 18, 8, 8, 54⟩,
  ⟨54, 20, 8, 10, 56⟩,
  ⟨54, 32, 8, 8, 36⟩,
  ⟨54, 34, 8, 10, 52⟩,
  ⟨54, 36, 8, 8, 54⟩,
  ⟨55, 1, 8, 8, 42⟩,
  ⟨55, 2, 8, 8, 42⟩,
  ⟨55, 4, 8, 6, 42⟩,
  ⟨55, 5, 8, 8, 66⟩,
  ⟨55, 16, 8, 6, 42⟩,
  ⟨55, 17, 8, 8, 66⟩,
  ⟨55, 18, 6, 8, 66⟩,
  ⟨55, 20, 8, 8, 68⟩,
  ⟨55, 21, 8, 8, 80⟩,
  ⟨55, 32, 8, 8, 42⟩,
  ⟨55, 33, 8, 8, 68⟩,
  ⟨55, 34, 6, 10, 64⟩,
  ⟨55, 36, 8, 8, 66⟩,
  ⟨55, 37, 8, 8, 78⟩,
  ⟨56, 8, 10, 8, 30⟩,
  ⟨56, 16, 8, 10, 30⟩,
  ⟨56, 32, 10, 8, 30⟩,
  ⟨56, 40, 10, 10, 40⟩,
  ⟨57, 1, 8, 8, 38⟩,
  ⟨57, 8, 8, 8, 38⟩,
  ⟨57, 9, 8, 8, 54⟩,
  ⟨57, 16, 8, 10, 36⟩,
  ⟨57, 17, 8, 10, 54⟩,
  ⟨57, 32, 8, 8, 38⟩,
  ⟨57, 33, 8, 8, 56⟩,
  ⟨57, 40, 8, 10, 56⟩,
  ⟨57, 41, 8, 10, 58⟩,
  ⟨58, 2, 10, 6, 38⟩,
  ⟨58, 8, 10, 8, 38⟩,
  ⟨58, 10, 8, 8, 58⟩,
  ⟨58, 16, 8, 10, 36⟩,
  ⟨58, 18, 8, 10, 54⟩,
  ⟨58, 32, 8, 8, 40⟩,
  ⟨58, 34, 8, 8, 56⟩,
  ⟨58, 40, 8, 8, 58⟩,
  ⟨58, 42, 8, 10, 60⟩,
  ⟨59, 1, 8, 8, 42⟩,
  ⟨59, 2, 8, 6, 42⟩,
  ⟨59, 8, 8, 6, 42⟩,
  ⟨59, 9, 8, 8, 66⟩,
  ⟨59, 10, 8, 8, 68⟩,
  ⟨59, 16, 8, 8, 42⟩,
  ⟨59, 17, 6, 10, 64⟩,
  ⟨59, 18, 6, 8, 66⟩,
  ⟨59, 32, 8, 8, 42⟩,
  ⟨59, 33, 8, 8, 68⟩,
  ⟨59, 34, 8, 8, 66⟩,
  ⟨59, 40, 8, 8, 66⟩,
  ⟨59, 41, 8, 8, 78⟩,
  ⟨59, 42, 8, 8, 80⟩,
  ⟨60, 4, 8, 8, 36⟩,
  ⟨60, 8, 8, 8, 36⟩,
  ⟨60, 16, 8, 8, 36⟩,
  ⟨60, 20, 8, 10, 54⟩,
  ⟨60, 32, 8, 8, 36⟩,
  ⟨60, 36, 8, 8, 54⟩,
  ⟨60, 40, 8, 10, 54⟩,
  ⟨61, 1, 8, 6, 42⟩,
  ⟨61, 4, 8, 6, 44⟩,
  ⟨61, 5, 8, 8, 68⟩,
  ⟨61, 8, 8, 8, 44⟩,
  ⟨61, 9, 8, 8, 68⟩,
  ⟨61, 16, 8, 8, 44⟩,
  ⟨61, 17, 8, 8, 68⟩,
  ⟨61, 20, 8, 8, 70⟩,
  ⟨61, 21, 8, 10, 80⟩,
  ⟨61, 32, 8, 8, 44⟩,
  ⟨61, 33, 8, 8, 68⟩,
  ⟨61, 36, 8, 8, 68⟩,
  ⟨61, 37, 8, 8, 78⟩,
  ⟨61, 40, 8, 10, 70⟩,
  ⟨61, 41, 8, 10, 80⟩]

theorem erdos1011PriceS10A5L9Range54Keys : erdos1011PriceS10A5L9Range54Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range54Domain 54 8 := by decide +kernel

theorem erdos1011PriceS10A5L9Range54Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range54Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range54 {R J : Nat}
    (hR : 54 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range54Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range54Keys erdos1011PriceS10A5L9Range54Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range54
