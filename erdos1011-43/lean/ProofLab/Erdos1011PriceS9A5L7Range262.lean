import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range262Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range262Table : List Erdos1011PriceWitness := [
  ⟨262, 2, 8, 8, 26⟩,
  ⟨262, 4, 8, 8, 26⟩,
  ⟨262, 256, 8, 8, 26⟩,
  ⟨262, 258, 8, 10, 36⟩,
  ⟨262, 260, 8, 10, 36⟩,
  ⟨263, 1, 8, 6, 32⟩,
  ⟨263, 2, 8, 8, 32⟩,
  ⟨263, 4, 8, 6, 32⟩,
  ⟨263, 5, 8, 8, 48⟩,
  ⟨263, 256, 8, 8, 32⟩,
  ⟨263, 257, 6, 8, 50⟩,
  ⟨263, 258, 6, 10, 48⟩,
  ⟨263, 260, 6, 8, 50⟩,
  ⟨263, 261, 6, 10, 54⟩,
  ⟨264, 8, 10, 8, 18⟩,
  ⟨264, 256, 8, 10, 18⟩,
  ⟨264, 264, 0, 10, 20⟩,
  ⟨265, 1, 8, 8, 28⟩,
  ⟨265, 8, 8, 8, 28⟩,
  ⟨265, 9, 8, 8, 36⟩,
  ⟨265, 256, 8, 10, 26⟩,
  ⟨265, 257, 6, 10, 36⟩,
  ⟨265, 264, 6, 10, 36⟩,
  ⟨265, 265, 0, 10, 30⟩,
  ⟨266, 2, 10, 6, 28⟩,
  ⟨266, 8, 10, 6, 28⟩,
  ⟨266, 10, 10, 8, 36⟩,
  ⟨266, 256, 6, 10, 26⟩,
  ⟨266, 258, 6, 10, 34⟩,
  ⟨266, 264, 6, 10, 34⟩,
  ⟨266, 266, 0, 10, 30⟩,
  ⟨267, 1, 8, 8, 34⟩,
  ⟨267, 2, 8, 6, 34⟩,
  ⟨267, 8, 8, 6, 32⟩,
  ⟨267, 9, 8, 8, 50⟩,
  ⟨267, 10, 8, 8, 50⟩,
  ⟨267, 256, 6, 8, 34⟩,
  ⟨267, 257, 6, 10, 46⟩,
  ⟨267, 258, 6, 8, 48⟩,
  ⟨267, 264, 6, 8, 48⟩,
  ⟨267, 265, 6, 10, 50⟩,
  ⟨267, 266, 6, 10, 52⟩,
  ⟨268, 4, 8, 8, 26⟩,
  ⟨268, 8, 8, 8, 26⟩,
  ⟨268, 256, 8, 8, 26⟩,
  ⟨268, 260, 8, 10, 36⟩,
  ⟨268, 264, 8, 10, 36⟩,
  ⟨269, 1, 8, 6, 32⟩,
  ⟨269, 4, 8, 6, 34⟩,
  ⟨269, 5, 8, 8, 50⟩,
  ⟨269, 8, 8, 8, 34⟩,
  ⟨269, 9, 8, 8, 50⟩,
  ⟨269, 256, 6, 8, 34⟩,
  ⟨269, 257, 6, 8, 48⟩,
  ⟨269, 260, 6, 8, 48⟩,
  ⟨269, 261, 6, 10, 52⟩,
  ⟨269, 264, 6, 10, 46⟩,
  ⟨269, 265, 6, 10, 50⟩,
  ⟨270, 2, 8, 6, 32⟩,
  ⟨270, 4, 8, 8, 32⟩,
  ⟨270, 8, 8, 6, 32⟩,
  ⟨270, 10, 8, 8, 48⟩,
  ⟨270, 256, 8, 8, 32⟩,
  ⟨270, 258, 6, 8, 50⟩,
  ⟨270, 260, 6, 10, 48⟩,
  ⟨270, 264, 6, 8, 50⟩,
  ⟨270, 266, 6, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range262Keys : erdos1011PriceS9A5L7Range262Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range262Domain 262 9 := by decide +kernel

theorem erdos1011PriceS9A5L7Range262Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range262Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range262 {R J : Nat}
    (hR : 262 ≤ R ∧ R < 271) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range262Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range262Keys erdos1011PriceS9A5L7Range262Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range262
