import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range263Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range263Table : List Erdos1011PriceWitness := [
  ⟨263, 1, 6, 6, 28⟩,
  ⟨263, 2, 6, 6, 28⟩,
  ⟨263, 4, 6, 6, 28⟩,
  ⟨263, 5, 6, 8, 42⟩,
  ⟨263, 256, 6, 6, 28⟩,
  ⟨263, 258, 6, 8, 42⟩,
  ⟨263, 260, 6, 6, 42⟩,
  ⟨264, 8, 8, 8, 16⟩,
  ⟨264, 256, 8, 8, 16⟩,
  ⟨264, 264, 0, 8, 16⟩,
  ⟨265, 1, 8, 8, 24⟩,
  ⟨265, 8, 8, 6, 24⟩,
  ⟨265, 9, 6, 8, 32⟩,
  ⟨265, 256, 8, 8, 24⟩,
  ⟨265, 264, 8, 8, 32⟩,
  ⟨266, 2, 6, 6, 22⟩,
  ⟨266, 8, 6, 6, 22⟩,
  ⟨266, 10, 6, 6, 30⟩,
  ⟨266, 256, 6, 6, 22⟩,
  ⟨266, 258, 6, 6, 30⟩,
  ⟨266, 264, 6, 6, 28⟩,
  ⟨266, 266, 0, 8, 24⟩,
  ⟨267, 1, 6, 8, 28⟩,
  ⟨267, 2, 8, 6, 30⟩,
  ⟨267, 8, 8, 4, 30⟩,
  ⟨267, 9, 6, 8, 42⟩,
  ⟨267, 10, 6, 6, 46⟩,
  ⟨267, 256, 6, 6, 32⟩,
  ⟨267, 258, 6, 6, 46⟩,
  ⟨267, 264, 6, 6, 44⟩,
  ⟨267, 266, 6, 8, 48⟩,
  ⟨268, 4, 8, 8, 24⟩,
  ⟨268, 8, 8, 8, 24⟩,
  ⟨268, 256, 8, 6, 24⟩,
  ⟨268, 260, 6, 8, 32⟩,
  ⟨268, 264, 8, 8, 32⟩,
  ⟨269, 1, 6, 6, 28⟩,
  ⟨269, 4, 6, 6, 28⟩,
  ⟨269, 5, 6, 8, 44⟩,
  ⟨269, 8, 6, 6, 28⟩,
  ⟨269, 9, 6, 6, 42⟩,
  ⟨269, 256, 6, 6, 28⟩,
  ⟨269, 260, 6, 6, 42⟩,
  ⟨269, 264, 6, 8, 40⟩,
  ⟨270, 2, 8, 6, 30⟩,
  ⟨270, 4, 6, 8, 28⟩,
  ⟨270, 8, 6, 6, 32⟩,
  ⟨270, 10, 6, 6, 46⟩,
  ⟨270, 256, 8, 4, 30⟩,
  ⟨270, 258, 6, 6, 46⟩,
  ⟨270, 260, 6, 8, 42⟩,
  ⟨270, 264, 6, 6, 44⟩,
  ⟨270, 266, 6, 8, 48⟩,
  ⟨271, 1, 6, 6, 30⟩,
  ⟨271, 2, 6, 6, 30⟩,
  ⟨271, 4, 6, 6, 30⟩,
  ⟨271, 5, 4, 8, 50⟩,
  ⟨271, 8, 6, 4, 30⟩,
  ⟨271, 9, 6, 6, 50⟩,
  ⟨271, 10, 6, 6, 50⟩,
  ⟨271, 256, 6, 4, 30⟩,
  ⟨271, 258, 6, 6, 50⟩,
  ⟨271, 260, 6, 6, 50⟩,
  ⟨271, 264, 6, 6, 48⟩,
  ⟨271, 266, 4, 8, 60⟩,
  ⟨272, 16, 8, 8, 16⟩,
  ⟨272, 256, 8, 8, 16⟩,
  ⟨272, 272, 0, 8, 16⟩,
  ⟨273, 1, 6, 8, 24⟩,
  ⟨273, 16, 8, 6, 22⟩,
  ⟨273, 17, 6, 8, 32⟩,
  ⟨273, 256, 6, 8, 24⟩,
  ⟨273, 272, 6, 8, 32⟩,
  ⟨274, 2, 6, 6, 24⟩,
  ⟨274, 16, 6, 8, 22⟩,
  ⟨274, 18, 6, 8, 28⟩,
  ⟨274, 256, 8, 6, 22⟩,
  ⟨274, 258, 6, 8, 32⟩,
  ⟨274, 272, 6, 8, 30⟩,
  ⟨274, 274, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L9Range263Keys : erdos1011PriceS9A4L9Range263Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range263Domain 263 12 := by decide +kernel

theorem erdos1011PriceS9A4L9Range263Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range263Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range263 {R J : Nat}
    (hR : 263 ≤ R ∧ R < 275) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range263Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range263Keys erdos1011PriceS9A4L9Range263Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range263
