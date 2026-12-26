import ProofLab.Erdos1011PriceS9A4L7Base

def erdos1011PriceS9A4L7Range262Domain : List Nat := (erdos1011CapUniverse 9 7 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L7Range262Table : List Erdos1011PriceWitness := [
  ⟨262, 2, 8, 8, 24⟩,
  ⟨262, 4, 8, 8, 24⟩,
  ⟨262, 256, 8, 8, 24⟩,
  ⟨262, 258, 8, 8, 32⟩,
  ⟨262, 260, 8, 8, 32⟩,
  ⟨263, 1, 8, 6, 32⟩,
  ⟨263, 2, 8, 8, 32⟩,
  ⟨263, 4, 8, 6, 32⟩,
  ⟨263, 5, 8, 8, 48⟩,
  ⟨263, 256, 8, 8, 32⟩,
  ⟨263, 257, 6, 8, 48⟩,
  ⟨263, 258, 6, 8, 44⟩,
  ⟨263, 260, 6, 8, 48⟩,
  ⟨263, 261, 6, 8, 48⟩,
  ⟨264, 8, 8, 8, 16⟩,
  ⟨264, 256, 8, 8, 16⟩,
  ⟨264, 264, 0, 8, 16⟩,
  ⟨265, 1, 8, 8, 24⟩,
  ⟨265, 8, 8, 8, 24⟩,
  ⟨265, 9, 8, 8, 32⟩,
  ⟨265, 256, 8, 8, 24⟩,
  ⟨265, 257, 6, 8, 32⟩,
  ⟨265, 264, 6, 8, 32⟩,
  ⟨265, 265, 0, 8, 24⟩,
  ⟨266, 2, 8, 6, 24⟩,
  ⟨266, 8, 8, 6, 24⟩,
  ⟨266, 10, 8, 8, 32⟩,
  ⟨266, 256, 6, 8, 24⟩,
  ⟨266, 258, 6, 8, 30⟩,
  ⟨266, 264, 6, 8, 30⟩,
  ⟨266, 266, 0, 8, 24⟩,
  ⟨267, 1, 8, 8, 32⟩,
  ⟨267, 2, 8, 6, 32⟩,
  ⟨267, 8, 8, 6, 30⟩,
  ⟨267, 9, 8, 8, 48⟩,
  ⟨267, 10, 8, 8, 48⟩,
  ⟨267, 256, 6, 8, 32⟩,
  ⟨267, 257, 6, 8, 42⟩,
  ⟨267, 258, 6, 8, 44⟩,
  ⟨267, 264, 6, 8, 46⟩,
  ⟨267, 265, 6, 8, 44⟩,
  ⟨267, 266, 6, 8, 46⟩,
  ⟨268, 4, 8, 8, 24⟩,
  ⟨268, 8, 8, 8, 24⟩,
  ⟨268, 256, 8, 8, 24⟩,
  ⟨268, 260, 8, 8, 32⟩,
  ⟨268, 264, 8, 8, 32⟩,
  ⟨269, 1, 8, 6, 30⟩,
  ⟨269, 4, 8, 6, 32⟩,
  ⟨269, 5, 8, 8, 48⟩,
  ⟨269, 8, 8, 8, 32⟩,
  ⟨269, 9, 8, 8, 48⟩,
  ⟨269, 256, 6, 8, 32⟩,
  ⟨269, 257, 6, 8, 46⟩,
  ⟨269, 260, 6, 8, 44⟩,
  ⟨269, 261, 6, 8, 46⟩,
  ⟨269, 264, 6, 8, 42⟩,
  ⟨269, 265, 6, 8, 44⟩,
  ⟨270, 2, 8, 6, 32⟩,
  ⟨270, 4, 8, 8, 32⟩,
  ⟨270, 8, 8, 6, 32⟩,
  ⟨270, 10, 8, 8, 48⟩,
  ⟨270, 256, 8, 8, 32⟩,
  ⟨270, 258, 6, 8, 48⟩,
  ⟨270, 260, 6, 8, 44⟩,
  ⟨270, 264, 6, 8, 48⟩,
  ⟨270, 266, 6, 8, 48⟩]

theorem erdos1011PriceS9A4L7Range262Keys : erdos1011PriceS9A4L7Range262Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L7Range262Domain 262 9 := by decide +kernel

theorem erdos1011PriceS9A4L7Range262Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 4) erdos1011PriceS9A4L7Limit erdos1011PriceS9A4L7Bad erdos1011PriceS9A4L7Range262Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L7Range262 {R J : Nat}
    (hR : 262 ≤ R ∧ R < 271) (hJ : J ∈ erdos1011CapUniverse 9 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L7Range262Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L7Range262Keys erdos1011PriceS9A4L7Range262Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L7Range262
