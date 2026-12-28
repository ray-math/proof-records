import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range145Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range145Table : List Erdos1011PriceWitness := [
  ⟨145, 1, 8, 8, 24⟩,
  ⟨145, 16, 8, 8, 24⟩,
  ⟨145, 17, 8, 8, 32⟩,
  ⟨145, 128, 8, 8, 24⟩,
  ⟨145, 129, 8, 8, 32⟩,
  ⟨145, 144, 8, 8, 32⟩,
  ⟨145, 145, 0, 8, 24⟩,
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
  ⟨147, 17, 8, 8, 48⟩,
  ⟨147, 18, 8, 8, 48⟩,
  ⟨147, 128, 8, 8, 32⟩,
  ⟨147, 129, 8, 8, 48⟩,
  ⟨147, 130, 8, 8, 48⟩,
  ⟨147, 144, 8, 8, 48⟩,
  ⟨147, 145, 8, 8, 48⟩,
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
  ⟨149, 17, 8, 8, 48⟩,
  ⟨149, 20, 8, 8, 48⟩,
  ⟨149, 21, 8, 8, 48⟩,
  ⟨149, 128, 8, 8, 32⟩,
  ⟨149, 129, 8, 8, 48⟩,
  ⟨149, 132, 8, 8, 48⟩,
  ⟨149, 133, 8, 8, 48⟩,
  ⟨149, 144, 8, 8, 48⟩,
  ⟨149, 145, 6, 8, 46⟩,
  ⟨149, 148, 8, 8, 48⟩,
  ⟨149, 149, 0, 8, 32⟩,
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
  ⟨151, 16, 8, 6, 40⟩,
  ⟨151, 17, 8, 8, 64⟩,
  ⟨151, 18, 8, 8, 64⟩,
  ⟨151, 20, 8, 8, 64⟩,
  ⟨151, 21, 8, 8, 72⟩,
  ⟨151, 128, 8, 8, 40⟩,
  ⟨151, 129, 8, 8, 64⟩,
  ⟨151, 130, 8, 8, 64⟩,
  ⟨151, 132, 8, 8, 64⟩,
  ⟨151, 133, 8, 8, 72⟩,
  ⟨151, 144, 8, 8, 64⟩,
  ⟨151, 145, 8, 8, 72⟩,
  ⟨151, 146, 6, 8, 72⟩,
  ⟨151, 148, 8, 8, 72⟩,
  ⟨151, 149, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range145Keys : erdos1011PriceS10A4L7Range145Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range145Domain 145 7 := by decide +kernel

theorem erdos1011PriceS10A4L7Range145Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range145Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range145 {R J : Nat}
    (hR : 145 ≤ R ∧ R < 152) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range145Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range145Keys erdos1011PriceS10A4L7Range145Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range145
