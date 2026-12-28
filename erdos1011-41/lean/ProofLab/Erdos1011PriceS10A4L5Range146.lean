import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range146Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range146Table : List Erdos1011PriceWitness := [
  ⟨146, 2, 8, 8, 24⟩,
  ⟨146, 16, 8, 8, 24⟩,
  ⟨146, 18, 8, 8, 32⟩,
  ⟨146, 128, 8, 8, 24⟩,
  ⟨146, 130, 8, 8, 32⟩,
  ⟨146, 144, 8, 8, 32⟩,
  ⟨146, 146, 0, 8, 24⟩,
  ⟨147, 1, 8, 8, 32⟩,
  ⟨147, 2, 8, 8, 32⟩,
  ⟨147, 16, 8, 8, 32⟩,
  ⟨147, 18, 8, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 8, 8, 48⟩,
  ⟨147, 130, 8, 8, 48⟩,
  ⟨147, 144, 8, 8, 48⟩,
  ⟨147, 146, 8, 8, 48⟩,
  ⟨148, 4, 8, 8, 24⟩,
  ⟨148, 16, 8, 8, 24⟩,
  ⟨148, 20, 8, 8, 32⟩,
  ⟨148, 128, 8, 8, 24⟩,
  ⟨148, 132, 8, 8, 32⟩,
  ⟨148, 144, 8, 8, 32⟩,
  ⟨148, 148, 0, 8, 24⟩,
  ⟨149, 1, 8, 8, 32⟩,
  ⟨149, 4, 8, 8, 32⟩,
  ⟨149, 5, 8, 8, 48⟩,
  ⟨149, 16, 8, 8, 32⟩,
  ⟨149, 20, 8, 8, 48⟩,
  ⟨149, 128, 8, 8, 32⟩,
  ⟨149, 129, 8, 8, 48⟩,
  ⟨149, 132, 8, 8, 48⟩,
  ⟨149, 133, 8, 8, 48⟩,
  ⟨149, 144, 8, 8, 48⟩,
  ⟨149, 148, 8, 8, 48⟩,
  ⟨150, 2, 8, 8, 32⟩,
  ⟨150, 4, 8, 8, 32⟩,
  ⟨150, 16, 8, 8, 32⟩,
  ⟨150, 18, 8, 8, 48⟩,
  ⟨150, 20, 8, 8, 48⟩,
  ⟨150, 128, 8, 8, 32⟩,
  ⟨150, 130, 8, 8, 48⟩,
  ⟨150, 132, 8, 8, 48⟩,
  ⟨150, 144, 8, 8, 48⟩,
  ⟨150, 146, 8, 8, 48⟩,
  ⟨150, 148, 8, 8, 48⟩,
  ⟨151, 1, 8, 8, 40⟩,
  ⟨151, 2, 8, 8, 40⟩,
  ⟨151, 4, 8, 8, 40⟩,
  ⟨151, 5, 8, 8, 64⟩,
  ⟨151, 16, 8, 8, 40⟩,
  ⟨151, 18, 8, 8, 64⟩,
  ⟨151, 20, 8, 8, 64⟩,
  ⟨151, 128, 8, 8, 40⟩,
  ⟨151, 129, 8, 8, 64⟩,
  ⟨151, 130, 8, 8, 64⟩,
  ⟨151, 132, 8, 8, 64⟩,
  ⟨151, 133, 8, 8, 72⟩,
  ⟨151, 144, 8, 8, 64⟩,
  ⟨151, 146, 8, 8, 72⟩,
  ⟨151, 148, 8, 8, 72⟩,
  ⟨152, 8, 8, 8, 24⟩,
  ⟨152, 16, 8, 8, 24⟩,
  ⟨152, 128, 8, 8, 24⟩,
  ⟨152, 136, 8, 8, 32⟩,
  ⟨152, 144, 8, 8, 32⟩,
  ⟨153, 1, 8, 8, 32⟩,
  ⟨153, 8, 8, 8, 32⟩,
  ⟨153, 9, 8, 8, 48⟩,
  ⟨153, 16, 8, 8, 32⟩,
  ⟨153, 128, 8, 8, 32⟩,
  ⟨153, 129, 8, 8, 48⟩,
  ⟨153, 136, 8, 8, 48⟩,
  ⟨153, 137, 8, 8, 48⟩,
  ⟨153, 144, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range146Keys : erdos1011PriceS10A4L5Range146Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range146Domain 146 8 := by decide +kernel

theorem erdos1011PriceS10A4L5Range146Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range146Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range146 {R J : Nat}
    (hR : 146 ≤ R ∧ R < 154) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range146Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range146Keys erdos1011PriceS10A4L5Range146Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range146
