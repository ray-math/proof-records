import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range104Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range104Table : List Erdos1011PriceWitness := [
  ⟨104, 8, 8, 8, 24⟩,
  ⟨104, 32, 8, 8, 24⟩,
  ⟨104, 40, 8, 8, 32⟩,
  ⟨104, 64, 8, 8, 24⟩,
  ⟨104, 72, 8, 8, 32⟩,
  ⟨104, 96, 6, 8, 32⟩,
  ⟨104, 104, 0, 8, 24⟩,
  ⟨105, 1, 8, 6, 32⟩,
  ⟨105, 8, 8, 6, 32⟩,
  ⟨105, 9, 8, 8, 48⟩,
  ⟨105, 32, 8, 8, 32⟩,
  ⟨105, 33, 8, 8, 48⟩,
  ⟨105, 40, 8, 8, 48⟩,
  ⟨105, 41, 8, 8, 48⟩,
  ⟨105, 64, 8, 8, 32⟩,
  ⟨105, 65, 8, 8, 48⟩,
  ⟨105, 72, 8, 8, 48⟩,
  ⟨105, 73, 8, 8, 48⟩,
  ⟨105, 96, 6, 8, 44⟩,
  ⟨105, 97, 6, 8, 44⟩,
  ⟨105, 104, 6, 8, 44⟩,
  ⟨105, 105, 0, 8, 32⟩,
  ⟨106, 2, 8, 6, 32⟩,
  ⟨106, 8, 8, 6, 32⟩,
  ⟨106, 10, 8, 8, 48⟩,
  ⟨106, 32, 8, 8, 32⟩,
  ⟨106, 34, 8, 8, 48⟩,
  ⟨106, 40, 8, 8, 48⟩,
  ⟨106, 42, 8, 8, 48⟩,
  ⟨106, 64, 8, 8, 32⟩,
  ⟨106, 66, 8, 8, 48⟩,
  ⟨106, 72, 8, 8, 48⟩,
  ⟨106, 74, 8, 8, 48⟩,
  ⟨106, 96, 6, 8, 44⟩,
  ⟨106, 98, 6, 8, 44⟩,
  ⟨106, 104, 6, 8, 44⟩,
  ⟨106, 106, 0, 8, 32⟩,
  ⟨107, 1, 8, 6, 40⟩,
  ⟨107, 2, 8, 6, 40⟩,
  ⟨107, 8, 8, 4, 38⟩,
  ⟨107, 9, 8, 6, 64⟩,
  ⟨107, 10, 8, 6, 64⟩,
  ⟨107, 32, 8, 8, 40⟩,
  ⟨107, 33, 6, 8, 62⟩,
  ⟨107, 34, 6, 8, 62⟩,
  ⟨107, 40, 6, 8, 64⟩,
  ⟨107, 41, 6, 8, 70⟩,
  ⟨107, 42, 6, 8, 70⟩,
  ⟨107, 64, 8, 8, 40⟩,
  ⟨107, 65, 6, 8, 62⟩,
  ⟨107, 66, 6, 8, 62⟩,
  ⟨107, 72, 6, 8, 64⟩,
  ⟨107, 73, 6, 8, 70⟩,
  ⟨107, 74, 6, 8, 70⟩,
  ⟨107, 96, 6, 8, 56⟩,
  ⟨107, 97, 4, 8, 60⟩,
  ⟨107, 98, 4, 8, 60⟩,
  ⟨107, 104, 6, 8, 64⟩,
  ⟨107, 105, 4, 8, 58⟩,
  ⟨107, 106, 4, 8, 58⟩,
  ⟨108, 4, 8, 8, 32⟩,
  ⟨108, 8, 8, 8, 32⟩,
  ⟨108, 32, 8, 8, 32⟩,
  ⟨108, 36, 8, 8, 48⟩,
  ⟨108, 40, 8, 8, 48⟩,
  ⟨108, 64, 8, 8, 32⟩,
  ⟨108, 68, 8, 8, 48⟩,
  ⟨108, 72, 8, 8, 48⟩,
  ⟨108, 96, 6, 8, 48⟩,
  ⟨108, 100, 6, 8, 46⟩,
  ⟨108, 104, 6, 8, 46⟩]

theorem erdos1011PriceS9A4L5Range104Keys : erdos1011PriceS9A4L5Range104Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range104Domain 104 5 := by decide +kernel

theorem erdos1011PriceS9A4L5Range104Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range104Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range104 {R J : Nat}
    (hR : 104 ≤ R ∧ R < 109) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range104Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range104Keys erdos1011PriceS9A4L5Range104Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range104
