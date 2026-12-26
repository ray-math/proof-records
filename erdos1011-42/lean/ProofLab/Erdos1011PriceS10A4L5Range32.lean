import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range32Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range32Table : List Erdos1011PriceWitness := [
  ⟨32, 32, 0, 8, 8⟩,
  ⟨33, 1, 8, 8, 16⟩,
  ⟨33, 32, 8, 8, 16⟩,
  ⟨33, 33, 0, 8, 16⟩,
  ⟨34, 2, 8, 8, 16⟩,
  ⟨34, 32, 8, 8, 16⟩,
  ⟨34, 34, 0, 8, 16⟩,
  ⟨35, 1, 8, 8, 24⟩,
  ⟨35, 2, 8, 8, 24⟩,
  ⟨35, 32, 8, 8, 24⟩,
  ⟨35, 33, 8, 8, 32⟩,
  ⟨35, 34, 8, 8, 32⟩,
  ⟨36, 4, 8, 8, 16⟩,
  ⟨36, 32, 8, 8, 16⟩,
  ⟨36, 36, 0, 8, 16⟩,
  ⟨37, 1, 8, 8, 24⟩,
  ⟨37, 4, 8, 8, 24⟩,
  ⟨37, 5, 8, 8, 32⟩,
  ⟨37, 32, 8, 8, 24⟩,
  ⟨37, 33, 8, 8, 32⟩,
  ⟨37, 36, 8, 8, 32⟩,
  ⟨37, 37, 0, 8, 24⟩,
  ⟨38, 2, 8, 8, 24⟩,
  ⟨38, 4, 8, 8, 24⟩,
  ⟨38, 32, 8, 8, 24⟩,
  ⟨38, 34, 8, 8, 32⟩,
  ⟨38, 36, 8, 8, 32⟩,
  ⟨39, 1, 8, 8, 32⟩,
  ⟨39, 2, 8, 8, 32⟩,
  ⟨39, 4, 8, 8, 32⟩,
  ⟨39, 5, 8, 8, 48⟩,
  ⟨39, 32, 8, 8, 32⟩,
  ⟨39, 33, 8, 8, 48⟩,
  ⟨39, 34, 8, 8, 48⟩,
  ⟨39, 36, 8, 8, 48⟩,
  ⟨39, 37, 8, 8, 48⟩,
  ⟨40, 8, 8, 8, 16⟩,
  ⟨40, 32, 8, 8, 16⟩,
  ⟨40, 40, 0, 8, 16⟩,
  ⟨41, 1, 8, 8, 24⟩,
  ⟨41, 8, 8, 8, 24⟩,
  ⟨41, 9, 8, 8, 32⟩,
  ⟨41, 32, 8, 8, 24⟩,
  ⟨41, 33, 8, 8, 32⟩,
  ⟨41, 40, 8, 8, 32⟩,
  ⟨41, 41, 0, 8, 24⟩,
  ⟨42, 2, 8, 8, 24⟩,
  ⟨42, 8, 8, 8, 24⟩,
  ⟨42, 10, 8, 8, 32⟩,
  ⟨42, 32, 8, 8, 24⟩,
  ⟨42, 34, 8, 8, 32⟩,
  ⟨42, 40, 8, 8, 32⟩,
  ⟨42, 42, 0, 8, 24⟩,
  ⟨43, 1, 8, 8, 32⟩,
  ⟨43, 2, 8, 8, 32⟩,
  ⟨43, 8, 8, 8, 32⟩,
  ⟨43, 9, 8, 8, 48⟩,
  ⟨43, 10, 8, 8, 48⟩,
  ⟨43, 32, 8, 8, 32⟩,
  ⟨43, 33, 8, 8, 48⟩,
  ⟨43, 34, 8, 8, 48⟩,
  ⟨43, 40, 8, 8, 48⟩,
  ⟨43, 41, 8, 8, 48⟩,
  ⟨43, 42, 8, 8, 48⟩,
  ⟨44, 4, 8, 8, 24⟩,
  ⟨44, 8, 8, 8, 24⟩,
  ⟨44, 32, 8, 8, 24⟩,
  ⟨44, 36, 8, 8, 32⟩,
  ⟨44, 40, 8, 8, 32⟩,
  ⟨45, 1, 8, 8, 32⟩,
  ⟨45, 4, 8, 8, 32⟩,
  ⟨45, 5, 8, 8, 48⟩,
  ⟨45, 8, 8, 8, 32⟩,
  ⟨45, 9, 8, 8, 48⟩,
  ⟨45, 32, 8, 8, 32⟩,
  ⟨45, 33, 8, 8, 48⟩,
  ⟨45, 36, 8, 8, 48⟩,
  ⟨45, 37, 8, 8, 48⟩,
  ⟨45, 40, 8, 8, 48⟩,
  ⟨45, 41, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range32Keys : erdos1011PriceS10A4L5Range32Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range32Domain 32 14 := by decide +kernel

theorem erdos1011PriceS10A4L5Range32Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range32Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range32 {R J : Nat}
    (hR : 32 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range32Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range32Keys erdos1011PriceS10A4L5Range32Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range32
