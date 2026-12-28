import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range120Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 8, 8, 32⟩,
  ⟨120, 16, 8, 8, 32⟩,
  ⟨120, 32, 8, 8, 32⟩,
  ⟨120, 40, 8, 8, 48⟩,
  ⟨120, 48, 8, 8, 48⟩,
  ⟨120, 64, 8, 8, 32⟩,
  ⟨120, 72, 8, 8, 48⟩,
  ⟨120, 80, 8, 8, 48⟩,
  ⟨120, 96, 6, 8, 48⟩,
  ⟨120, 104, 6, 8, 46⟩,
  ⟨120, 112, 6, 8, 46⟩,
  ⟨121, 1, 8, 6, 40⟩,
  ⟨121, 8, 8, 6, 40⟩,
  ⟨121, 9, 6, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 6, 8, 62⟩,
  ⟨121, 40, 6, 8, 62⟩,
  ⟨121, 41, 6, 8, 68⟩,
  ⟨121, 48, 6, 8, 60⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 65, 6, 8, 62⟩,
  ⟨121, 72, 6, 8, 62⟩,
  ⟨121, 73, 6, 8, 68⟩,
  ⟨121, 80, 6, 8, 60⟩,
  ⟨121, 96, 6, 8, 60⟩,
  ⟨121, 97, 6, 8, 66⟩,
  ⟨121, 104, 6, 8, 66⟩,
  ⟨121, 105, 6, 8, 60⟩,
  ⟨121, 112, 6, 8, 64⟩,
  ⟨122, 2, 8, 4, 38⟩,
  ⟨122, 8, 8, 6, 40⟩,
  ⟨122, 10, 8, 6, 64⟩,
  ⟨122, 16, 8, 6, 40⟩,
  ⟨122, 18, 8, 6, 64⟩,
  ⟨122, 32, 8, 8, 40⟩,
  ⟨122, 34, 6, 8, 64⟩,
  ⟨122, 40, 6, 8, 62⟩,
  ⟨122, 42, 6, 8, 70⟩,
  ⟨122, 48, 6, 8, 62⟩,
  ⟨122, 50, 6, 8, 70⟩,
  ⟨122, 64, 8, 8, 40⟩,
  ⟨122, 66, 6, 8, 64⟩,
  ⟨122, 72, 6, 8, 62⟩,
  ⟨122, 74, 6, 8, 70⟩,
  ⟨122, 80, 6, 8, 62⟩,
  ⟨122, 82, 6, 8, 70⟩,
  ⟨122, 96, 6, 8, 56⟩,
  ⟨122, 98, 6, 8, 64⟩,
  ⟨122, 104, 4, 8, 60⟩,
  ⟨122, 106, 4, 8, 58⟩,
  ⟨122, 112, 4, 8, 60⟩,
  ⟨122, 114, 4, 8, 58⟩]

theorem erdos1011PriceS9A4L5Range120Keys : erdos1011PriceS9A4L5Range120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range120Domain 120 3 := by decide +kernel

theorem erdos1011PriceS9A4L5Range120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range120Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range120Keys erdos1011PriceS9A4L5Range120Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range120
