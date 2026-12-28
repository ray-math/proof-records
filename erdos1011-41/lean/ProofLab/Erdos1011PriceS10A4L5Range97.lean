import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range97Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range97Table : List Erdos1011PriceWitness := [
  ⟨97, 1, 8, 8, 24⟩,
  ⟨97, 32, 8, 8, 24⟩,
  ⟨97, 33, 8, 8, 32⟩,
  ⟨97, 64, 8, 8, 24⟩,
  ⟨97, 65, 8, 8, 32⟩,
  ⟨97, 96, 8, 8, 32⟩,
  ⟨97, 97, 0, 8, 24⟩,
  ⟨98, 2, 8, 8, 24⟩,
  ⟨98, 32, 8, 8, 24⟩,
  ⟨98, 34, 8, 8, 32⟩,
  ⟨98, 64, 8, 8, 24⟩,
  ⟨98, 66, 8, 8, 32⟩,
  ⟨98, 96, 8, 8, 32⟩,
  ⟨98, 98, 0, 8, 24⟩,
  ⟨99, 1, 8, 8, 32⟩,
  ⟨99, 2, 8, 8, 32⟩,
  ⟨99, 32, 8, 8, 32⟩,
  ⟨99, 33, 8, 8, 48⟩,
  ⟨99, 34, 8, 8, 48⟩,
  ⟨99, 64, 8, 8, 32⟩,
  ⟨99, 65, 8, 8, 48⟩,
  ⟨99, 66, 8, 8, 48⟩,
  ⟨99, 96, 8, 8, 48⟩,
  ⟨99, 97, 8, 8, 48⟩,
  ⟨99, 98, 8, 8, 48⟩,
  ⟨100, 4, 8, 8, 24⟩,
  ⟨100, 32, 8, 8, 24⟩,
  ⟨100, 36, 8, 8, 32⟩,
  ⟨100, 64, 8, 8, 24⟩,
  ⟨100, 68, 8, 8, 32⟩,
  ⟨100, 96, 8, 8, 32⟩,
  ⟨100, 100, 0, 8, 24⟩,
  ⟨101, 1, 8, 8, 32⟩,
  ⟨101, 4, 8, 8, 32⟩,
  ⟨101, 5, 8, 8, 48⟩,
  ⟨101, 32, 8, 8, 32⟩,
  ⟨101, 33, 8, 8, 48⟩,
  ⟨101, 36, 8, 8, 48⟩,
  ⟨101, 37, 8, 8, 48⟩,
  ⟨101, 64, 8, 8, 32⟩,
  ⟨101, 65, 8, 8, 48⟩,
  ⟨101, 68, 8, 8, 48⟩,
  ⟨101, 69, 8, 8, 48⟩,
  ⟨101, 96, 8, 8, 48⟩,
  ⟨101, 97, 8, 8, 48⟩,
  ⟨101, 100, 8, 8, 48⟩,
  ⟨101, 101, 0, 8, 32⟩,
  ⟨102, 2, 8, 8, 32⟩,
  ⟨102, 4, 8, 8, 32⟩,
  ⟨102, 32, 8, 8, 32⟩,
  ⟨102, 34, 8, 8, 48⟩,
  ⟨102, 36, 8, 8, 48⟩,
  ⟨102, 64, 8, 8, 32⟩,
  ⟨102, 66, 8, 8, 48⟩,
  ⟨102, 68, 8, 8, 48⟩,
  ⟨102, 96, 8, 8, 48⟩,
  ⟨102, 98, 8, 8, 48⟩,
  ⟨102, 100, 8, 8, 48⟩,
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
  ⟨103, 65, 8, 8, 64⟩,
  ⟨103, 66, 8, 8, 64⟩,
  ⟨103, 68, 8, 8, 64⟩,
  ⟨103, 69, 8, 8, 72⟩,
  ⟨103, 96, 8, 8, 64⟩,
  ⟨103, 97, 8, 8, 72⟩,
  ⟨103, 98, 8, 8, 72⟩,
  ⟨103, 100, 8, 8, 72⟩,
  ⟨103, 101, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range97Keys : erdos1011PriceS10A4L5Range97Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range97Domain 97 7 := by decide +kernel

theorem erdos1011PriceS10A4L5Range97Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range97Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range97 {R J : Nat}
    (hR : 97 ≤ R ∧ R < 104) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range97Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range97Keys erdos1011PriceS10A4L5Range97Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range97
