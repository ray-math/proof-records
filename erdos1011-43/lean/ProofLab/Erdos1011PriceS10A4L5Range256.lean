import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range256Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range256Table : List Erdos1011PriceWitness := [
  ⟨256, 256, 0, 8, 8⟩,
  ⟨257, 1, 8, 8, 16⟩,
  ⟨257, 256, 8, 8, 16⟩,
  ⟨257, 257, 0, 8, 16⟩,
  ⟨258, 2, 8, 8, 16⟩,
  ⟨258, 256, 8, 8, 16⟩,
  ⟨258, 258, 0, 8, 16⟩,
  ⟨259, 1, 8, 8, 24⟩,
  ⟨259, 2, 8, 8, 24⟩,
  ⟨259, 256, 8, 8, 24⟩,
  ⟨259, 257, 8, 8, 32⟩,
  ⟨259, 258, 8, 8, 32⟩,
  ⟨260, 4, 8, 8, 16⟩,
  ⟨260, 256, 8, 8, 16⟩,
  ⟨260, 260, 0, 8, 16⟩,
  ⟨261, 1, 8, 8, 24⟩,
  ⟨261, 4, 8, 8, 24⟩,
  ⟨261, 5, 8, 8, 32⟩,
  ⟨261, 256, 8, 8, 24⟩,
  ⟨261, 257, 8, 8, 32⟩,
  ⟨261, 260, 8, 8, 32⟩,
  ⟨261, 261, 0, 8, 24⟩,
  ⟨262, 2, 8, 8, 24⟩,
  ⟨262, 4, 8, 8, 24⟩,
  ⟨262, 256, 8, 8, 24⟩,
  ⟨262, 258, 8, 8, 32⟩,
  ⟨262, 260, 8, 8, 32⟩,
  ⟨263, 1, 8, 8, 32⟩,
  ⟨263, 2, 8, 8, 32⟩,
  ⟨263, 4, 8, 8, 32⟩,
  ⟨263, 5, 8, 8, 48⟩,
  ⟨263, 256, 8, 8, 32⟩,
  ⟨263, 257, 8, 8, 48⟩,
  ⟨263, 258, 8, 8, 48⟩,
  ⟨263, 260, 8, 8, 48⟩,
  ⟨263, 261, 8, 8, 48⟩,
  ⟨264, 8, 8, 8, 16⟩,
  ⟨264, 256, 8, 8, 16⟩,
  ⟨264, 264, 0, 8, 16⟩,
  ⟨265, 1, 8, 8, 24⟩,
  ⟨265, 8, 8, 8, 24⟩,
  ⟨265, 9, 8, 8, 32⟩,
  ⟨265, 256, 8, 8, 24⟩,
  ⟨265, 257, 8, 8, 32⟩,
  ⟨265, 264, 8, 8, 32⟩,
  ⟨265, 265, 0, 8, 24⟩,
  ⟨266, 2, 8, 8, 24⟩,
  ⟨266, 8, 8, 8, 24⟩,
  ⟨266, 10, 8, 8, 32⟩,
  ⟨266, 256, 8, 8, 24⟩,
  ⟨266, 258, 8, 8, 32⟩,
  ⟨266, 264, 8, 8, 32⟩,
  ⟨266, 266, 0, 8, 24⟩,
  ⟨267, 1, 8, 8, 32⟩,
  ⟨267, 2, 8, 8, 32⟩,
  ⟨267, 8, 8, 8, 32⟩,
  ⟨267, 9, 8, 8, 48⟩,
  ⟨267, 10, 8, 8, 48⟩,
  ⟨267, 256, 8, 8, 32⟩,
  ⟨267, 257, 8, 8, 48⟩,
  ⟨267, 258, 8, 8, 48⟩,
  ⟨267, 264, 8, 8, 48⟩,
  ⟨267, 265, 8, 8, 48⟩,
  ⟨267, 266, 8, 8, 48⟩,
  ⟨268, 4, 8, 8, 24⟩,
  ⟨268, 8, 8, 8, 24⟩,
  ⟨268, 256, 8, 8, 24⟩,
  ⟨268, 260, 8, 8, 32⟩,
  ⟨268, 264, 8, 8, 32⟩,
  ⟨269, 1, 8, 8, 32⟩,
  ⟨269, 4, 8, 8, 32⟩,
  ⟨269, 5, 8, 8, 48⟩,
  ⟨269, 8, 8, 8, 32⟩,
  ⟨269, 9, 8, 8, 48⟩,
  ⟨269, 256, 8, 8, 32⟩,
  ⟨269, 257, 8, 8, 48⟩,
  ⟨269, 260, 8, 8, 48⟩,
  ⟨269, 261, 8, 8, 48⟩,
  ⟨269, 264, 8, 8, 48⟩,
  ⟨269, 265, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range256Keys : erdos1011PriceS10A4L5Range256Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range256Domain 256 14 := by decide +kernel

theorem erdos1011PriceS10A4L5Range256Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range256Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range256 {R J : Nat}
    (hR : 256 ≤ R ∧ R < 270) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range256Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range256Keys erdos1011PriceS10A4L5Range256Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range256
