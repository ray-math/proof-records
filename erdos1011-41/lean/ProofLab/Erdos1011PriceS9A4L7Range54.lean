import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range54Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range54Table : List Erdos1011PriceWitness := [
  ⟨54, 2, 8, 8, 32⟩,
  ⟨54, 4, 8, 8, 32⟩,
  ⟨54, 16, 8, 8, 32⟩,
  ⟨54, 18, 8, 8, 48⟩,
  ⟨54, 20, 8, 8, 48⟩,
  ⟨54, 32, 8, 8, 32⟩,
  ⟨54, 34, 6, 8, 48⟩,
  ⟨54, 36, 8, 8, 48⟩,
  ⟨55, 1, 8, 6, 40⟩,
  ⟨55, 2, 6, 8, 40⟩,
  ⟨55, 4, 8, 6, 40⟩,
  ⟨55, 5, 6, 8, 64⟩,
  ⟨55, 16, 8, 6, 40⟩,
  ⟨55, 17, 6, 8, 64⟩,
  ⟨55, 18, 6, 8, 58⟩,
  ⟨55, 20, 6, 8, 64⟩,
  ⟨55, 21, 6, 8, 70⟩,
  ⟨55, 32, 8, 6, 40⟩,
  ⟨55, 33, 6, 8, 64⟩,
  ⟨55, 34, 6, 8, 58⟩,
  ⟨55, 36, 6, 8, 64⟩,
  ⟨55, 37, 6, 8, 70⟩,
  ⟨56, 8, 8, 8, 24⟩,
  ⟨56, 16, 8, 8, 24⟩,
  ⟨56, 32, 8, 8, 24⟩,
  ⟨56, 40, 8, 8, 32⟩,
  ⟨57, 1, 8, 6, 32⟩,
  ⟨57, 8, 8, 8, 32⟩,
  ⟨57, 9, 8, 8, 48⟩,
  ⟨57, 16, 8, 8, 32⟩,
  ⟨57, 17, 8, 8, 48⟩,
  ⟨57, 32, 8, 8, 32⟩,
  ⟨57, 33, 8, 8, 48⟩,
  ⟨57, 40, 8, 8, 48⟩,
  ⟨57, 41, 8, 8, 48⟩,
  ⟨58, 2, 8, 6, 32⟩,
  ⟨58, 8, 8, 8, 32⟩,
  ⟨58, 10, 8, 8, 48⟩,
  ⟨58, 16, 8, 8, 32⟩,
  ⟨58, 18, 8, 8, 48⟩,
  ⟨58, 32, 8, 8, 32⟩,
  ⟨58, 34, 8, 8, 48⟩,
  ⟨58, 40, 8, 8, 48⟩,
  ⟨58, 42, 8, 8, 48⟩,
  ⟨59, 1, 8, 6, 40⟩,
  ⟨59, 2, 8, 6, 40⟩,
  ⟨59, 8, 8, 6, 40⟩,
  ⟨59, 9, 6, 8, 64⟩,
  ⟨59, 10, 6, 8, 64⟩,
  ⟨59, 16, 6, 8, 40⟩,
  ⟨59, 17, 6, 8, 58⟩,
  ⟨59, 18, 6, 8, 58⟩,
  ⟨59, 32, 8, 6, 40⟩,
  ⟨59, 33, 6, 8, 64⟩,
  ⟨59, 34, 6, 8, 64⟩,
  ⟨59, 40, 6, 8, 64⟩,
  ⟨59, 41, 6, 8, 70⟩,
  ⟨59, 42, 6, 8, 70⟩,
  ⟨60, 4, 8, 8, 32⟩,
  ⟨60, 8, 8, 8, 32⟩,
  ⟨60, 16, 8, 8, 32⟩,
  ⟨60, 20, 8, 8, 48⟩,
  ⟨60, 32, 8, 8, 32⟩,
  ⟨60, 36, 8, 8, 48⟩,
  ⟨60, 40, 8, 8, 48⟩,
  ⟨61, 1, 8, 4, 38⟩,
  ⟨61, 4, 8, 6, 40⟩,
  ⟨61, 5, 8, 6, 64⟩,
  ⟨61, 8, 8, 8, 40⟩,
  ⟨61, 9, 6, 8, 64⟩,
  ⟨61, 16, 8, 8, 40⟩,
  ⟨61, 17, 6, 8, 64⟩,
  ⟨61, 20, 6, 8, 62⟩,
  ⟨61, 21, 6, 8, 70⟩,
  ⟨61, 32, 8, 6, 40⟩,
  ⟨61, 33, 8, 6, 64⟩,
  ⟨61, 36, 8, 8, 64⟩,
  ⟨61, 37, 8, 8, 72⟩,
  ⟨61, 40, 6, 8, 62⟩,
  ⟨61, 41, 6, 8, 70⟩]

theorem erdos1011PriceS9A4L7Range54Keys : erdos1011PriceS9A4L7Range54Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range54Domain 54 8 := by decide +kernel

theorem erdos1011PriceS9A4L7Range54Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range54Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range54 {R J : Nat}
    (hR : 54 ≤ R ∧ R < 62) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range54Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range54Keys erdos1011PriceS9A4L7Range54Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range54
