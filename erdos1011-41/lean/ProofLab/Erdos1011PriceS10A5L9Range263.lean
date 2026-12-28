import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range263Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range263Table : List Erdos1011PriceWitness := [
  ⟨263, 1, 8, 8, 36⟩,
  ⟨263, 2, 8, 8, 36⟩,
  ⟨263, 4, 8, 8, 36⟩,
  ⟨263, 5, 8, 10, 54⟩,
  ⟨263, 256, 8, 8, 36⟩,
  ⟨263, 258, 8, 10, 54⟩,
  ⟨263, 260, 8, 8, 54⟩,
  ⟨264, 8, 10, 10, 20⟩,
  ⟨264, 256, 10, 10, 20⟩,
  ⟨264, 264, 0, 10, 20⟩,
  ⟨265, 1, 10, 10, 30⟩,
  ⟨265, 8, 10, 8, 30⟩,
  ⟨265, 9, 8, 10, 40⟩,
  ⟨265, 256, 10, 10, 30⟩,
  ⟨265, 264, 10, 10, 40⟩,
  ⟨266, 2, 8, 8, 28⟩,
  ⟨266, 8, 8, 8, 28⟩,
  ⟨266, 10, 8, 8, 38⟩,
  ⟨266, 256, 8, 8, 28⟩,
  ⟨266, 258, 8, 8, 38⟩,
  ⟨266, 264, 8, 8, 36⟩,
  ⟨266, 266, 0, 10, 30⟩,
  ⟨267, 1, 8, 10, 36⟩,
  ⟨267, 2, 10, 8, 38⟩,
  ⟨267, 8, 10, 6, 38⟩,
  ⟨267, 9, 8, 10, 54⟩,
  ⟨267, 10, 8, 8, 58⟩,
  ⟨267, 256, 8, 8, 40⟩,
  ⟨267, 258, 8, 8, 58⟩,
  ⟨267, 264, 8, 8, 56⟩,
  ⟨267, 266, 8, 10, 60⟩,
  ⟨268, 4, 10, 10, 30⟩,
  ⟨268, 8, 10, 10, 30⟩,
  ⟨268, 256, 10, 8, 30⟩,
  ⟨268, 260, 8, 10, 40⟩,
  ⟨268, 264, 10, 10, 40⟩,
  ⟨269, 1, 8, 8, 36⟩,
  ⟨269, 4, 8, 8, 36⟩,
  ⟨269, 5, 8, 10, 56⟩,
  ⟨269, 8, 8, 8, 36⟩,
  ⟨269, 9, 8, 8, 54⟩,
  ⟨269, 256, 8, 8, 36⟩,
  ⟨269, 260, 8, 8, 54⟩,
  ⟨269, 264, 8, 10, 52⟩,
  ⟨270, 2, 10, 8, 38⟩,
  ⟨270, 4, 8, 10, 36⟩,
  ⟨270, 8, 8, 8, 40⟩,
  ⟨270, 10, 8, 8, 58⟩,
  ⟨270, 256, 10, 6, 38⟩,
  ⟨270, 258, 8, 8, 58⟩,
  ⟨270, 260, 8, 10, 54⟩,
  ⟨270, 264, 8, 8, 56⟩,
  ⟨270, 266, 8, 10, 60⟩,
  ⟨271, 1, 8, 8, 40⟩,
  ⟨271, 2, 8, 8, 40⟩,
  ⟨271, 4, 8, 8, 40⟩,
  ⟨271, 5, 6, 10, 66⟩,
  ⟨271, 8, 8, 6, 40⟩,
  ⟨271, 9, 8, 8, 66⟩,
  ⟨271, 10, 8, 8, 66⟩,
  ⟨271, 256, 8, 6, 40⟩,
  ⟨271, 258, 8, 8, 66⟩,
  ⟨271, 260, 8, 8, 66⟩,
  ⟨271, 264, 8, 8, 64⟩,
  ⟨271, 266, 6, 10, 78⟩,
  ⟨272, 16, 10, 10, 20⟩,
  ⟨272, 256, 10, 10, 20⟩,
  ⟨272, 272, 0, 10, 20⟩,
  ⟨273, 1, 8, 10, 30⟩,
  ⟨273, 16, 10, 8, 28⟩,
  ⟨273, 17, 8, 10, 40⟩,
  ⟨273, 256, 8, 10, 30⟩,
  ⟨273, 272, 8, 10, 40⟩,
  ⟨274, 2, 8, 8, 30⟩,
  ⟨274, 16, 8, 10, 28⟩,
  ⟨274, 18, 8, 10, 36⟩,
  ⟨274, 256, 10, 8, 28⟩,
  ⟨274, 258, 8, 10, 40⟩,
  ⟨274, 272, 8, 10, 38⟩,
  ⟨274, 274, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L9Range263Keys : erdos1011PriceS10A5L9Range263Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range263Domain 263 12 := by decide +kernel

theorem erdos1011PriceS10A5L9Range263Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range263Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range263 {R J : Nat}
    (hR : 263 ≤ R ∧ R < 275) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range263Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range263Keys erdos1011PriceS10A5L9Range263Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range263
