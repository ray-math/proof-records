import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range54Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range54Table : List Erdos1011PriceWitness := [
  ⟨54, 2, 6, 6, 28⟩,
  ⟨54, 4, 6, 6, 28⟩,
  ⟨54, 16, 6, 6, 28⟩,
  ⟨54, 18, 6, 6, 42⟩,
  ⟨54, 20, 6, 8, 44⟩,
  ⟨54, 32, 6, 6, 28⟩,
  ⟨54, 34, 6, 8, 40⟩,
  ⟨54, 36, 6, 6, 42⟩,
  ⟨55, 1, 6, 6, 32⟩,
  ⟨55, 2, 6, 6, 32⟩,
  ⟨55, 4, 6, 4, 32⟩,
  ⟨55, 5, 6, 6, 50⟩,
  ⟨55, 16, 6, 4, 32⟩,
  ⟨55, 17, 6, 6, 50⟩,
  ⟨55, 18, 4, 6, 50⟩,
  ⟨55, 20, 6, 6, 52⟩,
  ⟨55, 21, 6, 6, 62⟩,
  ⟨55, 32, 6, 6, 32⟩,
  ⟨55, 33, 6, 6, 52⟩,
  ⟨55, 34, 4, 8, 48⟩,
  ⟨55, 36, 6, 6, 50⟩,
  ⟨55, 37, 4, 6, 60⟩,
  ⟨56, 8, 8, 6, 24⟩,
  ⟨56, 16, 6, 8, 24⟩,
  ⟨56, 32, 8, 6, 24⟩,
  ⟨56, 40, 8, 8, 32⟩,
  ⟨57, 1, 6, 6, 30⟩,
  ⟨57, 8, 6, 6, 30⟩,
  ⟨57, 9, 6, 6, 42⟩,
  ⟨57, 16, 6, 8, 28⟩,
  ⟨57, 17, 6, 8, 42⟩,
  ⟨57, 32, 6, 6, 30⟩,
  ⟨57, 33, 6, 6, 44⟩,
  ⟨57, 40, 6, 8, 44⟩,
  ⟨57, 41, 6, 8, 46⟩,
  ⟨58, 2, 8, 4, 30⟩,
  ⟨58, 8, 8, 6, 30⟩,
  ⟨58, 10, 6, 6, 46⟩,
  ⟨58, 16, 6, 8, 28⟩,
  ⟨58, 18, 6, 8, 42⟩,
  ⟨58, 32, 6, 6, 32⟩,
  ⟨58, 34, 6, 6, 44⟩,
  ⟨58, 40, 6, 6, 46⟩,
  ⟨58, 42, 6, 8, 48⟩,
  ⟨59, 1, 6, 6, 32⟩,
  ⟨59, 2, 6, 4, 32⟩,
  ⟨59, 8, 6, 4, 32⟩,
  ⟨59, 9, 6, 6, 50⟩,
  ⟨59, 10, 6, 6, 52⟩,
  ⟨59, 16, 6, 6, 32⟩,
  ⟨59, 17, 4, 8, 48⟩,
  ⟨59, 18, 4, 6, 50⟩,
  ⟨59, 32, 6, 6, 32⟩,
  ⟨59, 33, 6, 6, 52⟩,
  ⟨59, 34, 6, 6, 50⟩,
  ⟨59, 40, 6, 6, 50⟩,
  ⟨59, 41, 4, 6, 60⟩,
  ⟨59, 42, 6, 6, 62⟩,
  ⟨60, 4, 6, 6, 28⟩,
  ⟨60, 8, 6, 6, 28⟩,
  ⟨60, 16, 6, 6, 28⟩,
  ⟨60, 20, 6, 8, 42⟩,
  ⟨60, 32, 6, 6, 28⟩,
  ⟨60, 36, 6, 6, 42⟩,
  ⟨60, 40, 6, 8, 42⟩,
  ⟨61, 1, 6, 4, 32⟩,
  ⟨61, 4, 6, 4, 34⟩,
  ⟨61, 5, 6, 6, 52⟩,
  ⟨61, 8, 6, 6, 34⟩,
  ⟨61, 9, 6, 6, 52⟩,
  ⟨61, 16, 6, 6, 34⟩,
  ⟨61, 17, 6, 6, 52⟩,
  ⟨61, 20, 6, 6, 54⟩,
  ⟨61, 21, 6, 8, 62⟩,
  ⟨61, 32, 6, 6, 34⟩,
  ⟨61, 33, 6, 6, 52⟩,
  ⟨61, 36, 6, 6, 52⟩,
  ⟨61, 37, 6, 6, 60⟩,
  ⟨61, 40, 4, 8, 54⟩,
  ⟨61, 41, 4, 8, 62⟩]

theorem erdos1011PriceS9A4L9Range54Keys : erdos1011PriceS9A4L9Range54Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range54Domain 54 8 := by decide +kernel

theorem erdos1011PriceS9A4L9Range54Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range54Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range54 {R J : Nat}
    (hR : 54 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range54Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range54Keys erdos1011PriceS9A4L9Range54Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range54
