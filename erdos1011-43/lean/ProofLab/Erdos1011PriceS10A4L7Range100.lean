import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range100Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range100Table : List Erdos1011PriceWitness := [
  ⟨100, 4, 8, 8, 24⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 8, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 8, 8, 32⟩,
  ⟨101, 1, 8, 8, 32⟩,
  ⟨101, 4, 8, 8, 32⟩,
  ⟨101, 5, 8, 8, 48⟩,
  ⟨101, 32, 8, 8, 32⟩,
  ⟨101, 33, 8, 8, 48⟩,
  ⟨101, 36, 8, 8, 48⟩,
  ⟨101, 37, 8, 8, 48⟩,
  ⟨101, 64, 8, 8, 32⟩,
  ⟨101, 68, 8, 8, 48⟩,
  ⟨102, 2, 8, 8, 32⟩,
  ⟨102, 4, 8, 8, 32⟩,
  ⟨102, 32, 8, 8, 32⟩,
  ⟨102, 34, 8, 8, 48⟩,
  ⟨102, 36, 8, 8, 48⟩,
  ⟨102, 64, 8, 8, 32⟩,
  ⟨102, 66, 8, 8, 48⟩,
  ⟨102, 68, 8, 8, 48⟩,
  ⟨103, 1, 8, 8, 40⟩,
  ⟨103, 2, 8, 8, 40⟩,
  ⟨103, 4, 8, 8, 40⟩,
  ⟨103, 5, 8, 8, 64⟩,
  ⟨103, 32, 8, 8, 40⟩,
  ⟨103, 33, 8, 8, 64⟩,
  ⟨103, 34, 8, 8, 64⟩,
  ⟨103, 36, 8, 8, 64⟩,
  ⟨103, 37, 8, 8, 72⟩,
  ⟨103, 64, 8, 8, 40⟩,
  ⟨103, 66, 8, 8, 64⟩,
  ⟨103, 68, 8, 8, 64⟩,
  ⟨104, 8, 8, 8, 24⟩,
  ⟨104, 32, 8, 8, 24⟩,
  ⟨104, 40, 8, 8, 32⟩,
  ⟨104, 64, 8, 8, 24⟩,
  ⟨104, 72, 8, 8, 32⟩,
  ⟨105, 1, 8, 8, 32⟩,
  ⟨105, 8, 8, 8, 32⟩,
  ⟨105, 9, 8, 8, 48⟩,
  ⟨105, 32, 8, 8, 32⟩,
  ⟨105, 33, 8, 8, 48⟩,
  ⟨105, 40, 8, 8, 48⟩,
  ⟨105, 41, 8, 8, 48⟩,
  ⟨105, 64, 8, 8, 32⟩,
  ⟨105, 72, 8, 8, 48⟩,
  ⟨106, 2, 8, 8, 32⟩,
  ⟨106, 8, 8, 8, 32⟩,
  ⟨106, 10, 8, 8, 48⟩,
  ⟨106, 32, 8, 8, 32⟩,
  ⟨106, 34, 8, 8, 48⟩,
  ⟨106, 40, 8, 8, 48⟩,
  ⟨106, 42, 8, 8, 48⟩,
  ⟨106, 64, 8, 8, 32⟩,
  ⟨106, 66, 8, 8, 48⟩,
  ⟨106, 72, 8, 8, 48⟩,
  ⟨106, 74, 8, 8, 48⟩,
  ⟨107, 1, 8, 8, 40⟩,
  ⟨107, 2, 8, 8, 40⟩,
  ⟨107, 8, 8, 6, 40⟩,
  ⟨107, 9, 8, 8, 64⟩,
  ⟨107, 10, 8, 8, 64⟩,
  ⟨107, 32, 8, 8, 40⟩,
  ⟨107, 33, 8, 8, 64⟩,
  ⟨107, 34, 8, 8, 64⟩,
  ⟨107, 40, 8, 8, 64⟩,
  ⟨107, 41, 8, 8, 72⟩,
  ⟨107, 42, 8, 8, 72⟩,
  ⟨107, 64, 8, 8, 40⟩,
  ⟨107, 66, 8, 8, 64⟩,
  ⟨107, 72, 8, 8, 64⟩,
  ⟨107, 74, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range100Keys : erdos1011PriceS10A4L7Range100Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range100Domain 100 8 := by decide +kernel

theorem erdos1011PriceS10A4L7Range100Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range100Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range100 {R J : Nat}
    (hR : 100 ≤ R ∧ R < 108) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range100Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range100Keys erdos1011PriceS10A4L7Range100Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range100
