import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range256Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range256Table : List Erdos1011PriceWitness := [
  ⟨256, 256, 0, 10, 10⟩,
  ⟨257, 1, 10, 10, 20⟩,
  ⟨257, 256, 10, 10, 20⟩,
  ⟨257, 257, 0, 10, 20⟩,
  ⟨258, 2, 10, 10, 20⟩,
  ⟨258, 256, 10, 10, 20⟩,
  ⟨258, 258, 0, 10, 20⟩,
  ⟨259, 1, 10, 10, 30⟩,
  ⟨259, 2, 10, 10, 30⟩,
  ⟨259, 256, 10, 10, 30⟩,
  ⟨259, 257, 8, 10, 40⟩,
  ⟨259, 258, 8, 10, 40⟩,
  ⟨260, 4, 10, 10, 20⟩,
  ⟨260, 256, 10, 10, 20⟩,
  ⟨260, 260, 0, 10, 20⟩,
  ⟨261, 1, 10, 8, 30⟩,
  ⟨261, 4, 10, 8, 30⟩,
  ⟨261, 5, 10, 10, 40⟩,
  ⟨261, 256, 8, 10, 30⟩,
  ⟨261, 257, 8, 10, 38⟩,
  ⟨261, 260, 8, 10, 38⟩,
  ⟨261, 261, 0, 10, 30⟩,
  ⟨262, 2, 10, 10, 30⟩,
  ⟨262, 4, 10, 10, 30⟩,
  ⟨262, 256, 10, 10, 30⟩,
  ⟨262, 258, 8, 10, 40⟩,
  ⟨262, 260, 8, 10, 40⟩,
  ⟨263, 1, 10, 8, 40⟩,
  ⟨263, 2, 10, 10, 40⟩,
  ⟨263, 4, 10, 8, 40⟩,
  ⟨263, 5, 8, 10, 60⟩,
  ⟨263, 256, 10, 10, 40⟩,
  ⟨263, 257, 8, 10, 58⟩,
  ⟨263, 258, 8, 10, 56⟩,
  ⟨263, 260, 8, 10, 58⟩,
  ⟨263, 261, 8, 10, 58⟩,
  ⟨264, 8, 10, 10, 20⟩,
  ⟨264, 256, 10, 10, 20⟩,
  ⟨264, 264, 0, 10, 20⟩,
  ⟨265, 1, 10, 8, 30⟩,
  ⟨265, 8, 10, 8, 30⟩,
  ⟨265, 9, 10, 10, 40⟩,
  ⟨265, 256, 8, 10, 30⟩,
  ⟨265, 257, 8, 10, 38⟩,
  ⟨265, 264, 8, 10, 38⟩,
  ⟨265, 265, 0, 10, 30⟩,
  ⟨266, 2, 10, 8, 30⟩,
  ⟨266, 8, 10, 8, 30⟩,
  ⟨266, 10, 10, 10, 40⟩,
  ⟨266, 256, 8, 10, 30⟩,
  ⟨266, 258, 8, 10, 38⟩,
  ⟨266, 264, 8, 10, 38⟩,
  ⟨266, 266, 0, 10, 30⟩,
  ⟨267, 1, 10, 8, 40⟩,
  ⟨267, 2, 10, 8, 40⟩,
  ⟨267, 8, 10, 6, 38⟩,
  ⟨267, 9, 10, 8, 60⟩,
  ⟨267, 10, 10, 8, 60⟩,
  ⟨267, 256, 8, 10, 38⟩,
  ⟨267, 257, 8, 10, 54⟩,
  ⟨267, 258, 8, 10, 54⟩,
  ⟨267, 264, 8, 10, 56⟩,
  ⟨267, 265, 8, 10, 56⟩,
  ⟨267, 266, 8, 10, 56⟩,
  ⟨268, 4, 10, 10, 30⟩,
  ⟨268, 8, 10, 10, 30⟩,
  ⟨268, 256, 10, 10, 30⟩,
  ⟨268, 260, 8, 10, 40⟩,
  ⟨268, 264, 8, 10, 40⟩,
  ⟨269, 1, 10, 6, 38⟩,
  ⟨269, 4, 10, 8, 40⟩,
  ⟨269, 5, 10, 8, 60⟩,
  ⟨269, 8, 10, 8, 40⟩,
  ⟨269, 9, 10, 8, 60⟩,
  ⟨269, 256, 8, 10, 38⟩,
  ⟨269, 257, 8, 10, 56⟩,
  ⟨269, 260, 8, 10, 54⟩,
  ⟨269, 261, 8, 10, 56⟩,
  ⟨269, 264, 8, 10, 54⟩,
  ⟨269, 265, 8, 10, 56⟩]

theorem erdos1011PriceS9A5L5Range256Keys : erdos1011PriceS9A5L5Range256Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range256Domain 256 14 := by decide +kernel

theorem erdos1011PriceS9A5L5Range256Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range256Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range256 {R J : Nat}
    (hR : 256 ≤ R ∧ R < 270) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range256Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range256Keys erdos1011PriceS9A5L5Range256Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range256
