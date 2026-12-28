import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range262Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range262Table : List Erdos1011PriceWitness := [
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
  ⟨269, 265, 8, 8, 48⟩,
  ⟨270, 2, 8, 8, 32⟩,
  ⟨270, 4, 8, 8, 32⟩,
  ⟨270, 8, 8, 8, 32⟩,
  ⟨270, 10, 8, 8, 48⟩,
  ⟨270, 256, 8, 8, 32⟩,
  ⟨270, 258, 8, 8, 48⟩,
  ⟨270, 260, 8, 8, 48⟩,
  ⟨270, 264, 8, 8, 48⟩,
  ⟨270, 266, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L7Range262Keys : erdos1011PriceS10A4L7Range262Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range262Domain 262 9 := by decide +kernel

theorem erdos1011PriceS10A4L7Range262Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range262Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range262 {R J : Nat}
    (hR : 262 ≤ R ∧ R < 271) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range262Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range262Keys erdos1011PriceS10A4L7Range262Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range262
