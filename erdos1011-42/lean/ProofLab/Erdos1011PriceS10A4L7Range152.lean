import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range152Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range152Table : List Erdos1011PriceWitness := [
  ⟨152, 8, 8, 8, 24⟩,
  ⟨152, 16, 8, 8, 24⟩,
  ⟨152, 128, 8, 8, 24⟩,
  ⟨152, 136, 8, 8, 32⟩,
  ⟨152, 144, 8, 8, 32⟩,
  ⟨153, 1, 8, 8, 32⟩,
  ⟨153, 8, 8, 8, 32⟩,
  ⟨153, 9, 8, 8, 48⟩,
  ⟨153, 16, 8, 8, 32⟩,
  ⟨153, 17, 8, 8, 48⟩,
  ⟨153, 128, 8, 8, 32⟩,
  ⟨153, 129, 8, 8, 48⟩,
  ⟨153, 136, 8, 8, 48⟩,
  ⟨153, 137, 8, 8, 48⟩,
  ⟨153, 144, 8, 8, 48⟩,
  ⟨153, 145, 8, 8, 48⟩,
  ⟨154, 2, 8, 8, 32⟩,
  ⟨154, 8, 8, 8, 32⟩,
  ⟨154, 10, 8, 8, 48⟩,
  ⟨154, 16, 8, 8, 32⟩,
  ⟨154, 18, 8, 8, 48⟩,
  ⟨154, 128, 8, 8, 32⟩,
  ⟨154, 130, 8, 8, 48⟩,
  ⟨154, 136, 8, 8, 48⟩,
  ⟨154, 138, 8, 8, 48⟩,
  ⟨154, 144, 8, 8, 48⟩,
  ⟨154, 146, 8, 8, 48⟩,
  ⟨155, 1, 8, 8, 40⟩,
  ⟨155, 2, 8, 8, 40⟩,
  ⟨155, 8, 8, 8, 40⟩,
  ⟨155, 9, 8, 8, 64⟩,
  ⟨155, 10, 8, 8, 64⟩,
  ⟨155, 16, 8, 8, 40⟩,
  ⟨155, 17, 8, 8, 64⟩,
  ⟨155, 18, 8, 8, 64⟩,
  ⟨155, 128, 8, 8, 40⟩,
  ⟨155, 129, 8, 8, 64⟩,
  ⟨155, 130, 8, 8, 64⟩,
  ⟨155, 136, 8, 8, 64⟩,
  ⟨155, 137, 6, 8, 72⟩,
  ⟨155, 138, 8, 8, 72⟩,
  ⟨155, 144, 8, 8, 64⟩,
  ⟨155, 145, 6, 8, 68⟩,
  ⟨155, 146, 6, 8, 72⟩,
  ⟨156, 4, 8, 8, 32⟩,
  ⟨156, 8, 8, 8, 32⟩,
  ⟨156, 16, 8, 8, 32⟩,
  ⟨156, 20, 8, 8, 48⟩,
  ⟨156, 128, 8, 8, 32⟩,
  ⟨156, 132, 8, 8, 48⟩,
  ⟨156, 136, 8, 8, 48⟩,
  ⟨156, 144, 8, 8, 48⟩,
  ⟨156, 148, 8, 8, 48⟩,
  ⟨157, 1, 8, 6, 40⟩,
  ⟨157, 4, 8, 8, 40⟩,
  ⟨157, 5, 8, 8, 64⟩,
  ⟨157, 8, 8, 8, 40⟩,
  ⟨157, 9, 8, 8, 64⟩,
  ⟨157, 16, 8, 8, 40⟩,
  ⟨157, 17, 8, 8, 64⟩,
  ⟨157, 20, 8, 8, 64⟩,
  ⟨157, 21, 8, 8, 72⟩,
  ⟨157, 128, 8, 8, 40⟩,
  ⟨157, 129, 8, 8, 64⟩,
  ⟨157, 132, 8, 8, 64⟩,
  ⟨157, 133, 8, 8, 72⟩,
  ⟨157, 136, 8, 8, 64⟩,
  ⟨157, 137, 6, 8, 72⟩,
  ⟨157, 144, 8, 8, 64⟩,
  ⟨157, 145, 8, 8, 72⟩,
  ⟨157, 148, 8, 8, 72⟩,
  ⟨157, 149, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range152Keys : erdos1011PriceS10A4L7Range152Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range152Domain 152 6 := by decide +kernel

theorem erdos1011PriceS10A4L7Range152Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range152Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range152 {R J : Nat}
    (hR : 152 ≤ R ∧ R < 158) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range152Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range152Keys erdos1011PriceS10A4L7Range152Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range152
