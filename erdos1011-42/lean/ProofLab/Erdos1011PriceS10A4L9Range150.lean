import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range150Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range150Table : List Erdos1011PriceWitness := [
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
  ⟨151, 18, 6, 8, 62⟩,
  ⟨151, 20, 8, 8, 64⟩,
  ⟨151, 21, 8, 8, 72⟩,
  ⟨151, 128, 8, 6, 40⟩,
  ⟨151, 129, 8, 8, 64⟩,
  ⟨151, 130, 6, 8, 62⟩,
  ⟨151, 132, 8, 8, 64⟩,
  ⟨151, 133, 8, 8, 72⟩,
  ⟨151, 144, 8, 6, 64⟩,
  ⟨151, 145, 8, 8, 72⟩,
  ⟨151, 146, 6, 8, 68⟩,
  ⟨151, 148, 8, 8, 72⟩,
  ⟨151, 149, 8, 8, 64⟩,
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
  ⟨155, 17, 6, 8, 62⟩,
  ⟨155, 18, 6, 8, 62⟩,
  ⟨155, 128, 8, 6, 40⟩,
  ⟨155, 129, 8, 8, 64⟩,
  ⟨155, 130, 8, 8, 64⟩,
  ⟨155, 136, 8, 8, 64⟩,
  ⟨155, 137, 6, 8, 72⟩,
  ⟨155, 138, 6, 8, 72⟩,
  ⟨155, 144, 6, 8, 64⟩,
  ⟨155, 145, 6, 8, 68⟩,
  ⟨155, 146, 6, 8, 68⟩]

theorem erdos1011PriceS10A4L9Range150Keys : erdos1011PriceS10A4L9Range150Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range150Domain 150 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range150Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range150Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range150 {R J : Nat}
    (hR : 150 ≤ R ∧ R < 156) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range150Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range150Keys erdos1011PriceS10A4L9Range150Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range150
