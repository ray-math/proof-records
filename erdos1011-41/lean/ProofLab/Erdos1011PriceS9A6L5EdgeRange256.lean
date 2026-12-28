import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange256Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange256Table : List Erdos1011PriceWitness := [
  ⟨256, 256, 0, 12, 12⟩,
  ⟨257, 1, 10, 10, 26⟩,
  ⟨257, 256, 10, 12, 22⟩,
  ⟨257, 257, 0, 12, 24⟩,
  ⟨258, 2, 10, 10, 26⟩,
  ⟨258, 256, 10, 12, 22⟩,
  ⟨258, 258, 0, 12, 24⟩,
  ⟨259, 1, 10, 10, 32⟩,
  ⟨259, 2, 10, 10, 32⟩,
  ⟨259, 256, 10, 10, 32⟩,
  ⟨259, 257, 8, 12, 44⟩,
  ⟨259, 258, 8, 12, 44⟩,
  ⟨260, 4, 10, 10, 26⟩,
  ⟨260, 256, 10, 12, 22⟩,
  ⟨260, 260, 0, 12, 24⟩,
  ⟨261, 1, 10, 8, 34⟩,
  ⟨261, 4, 10, 8, 34⟩,
  ⟨261, 5, 10, 10, 44⟩,
  ⟨261, 256, 8, 12, 32⟩,
  ⟨261, 257, 8, 12, 42⟩,
  ⟨261, 260, 8, 12, 42⟩,
  ⟨261, 261, 0, 12, 36⟩,
  ⟨262, 2, 10, 10, 32⟩,
  ⟨262, 4, 10, 10, 32⟩,
  ⟨262, 256, 10, 10, 32⟩,
  ⟨262, 258, 8, 12, 44⟩,
  ⟨262, 260, 8, 12, 44⟩,
  ⟨263, 1, 10, 8, 40⟩,
  ⟨263, 2, 10, 10, 40⟩,
  ⟨263, 4, 10, 8, 40⟩,
  ⟨263, 5, 8, 10, 60⟩,
  ⟨263, 256, 10, 10, 40⟩,
  ⟨263, 257, 8, 10, 60⟩,
  ⟨263, 258, 8, 10, 60⟩,
  ⟨263, 260, 8, 10, 60⟩,
  ⟨263, 261, 8, 10, 64⟩,
  ⟨264, 8, 10, 10, 26⟩,
  ⟨264, 256, 10, 12, 22⟩,
  ⟨264, 264, 0, 12, 24⟩,
  ⟨265, 1, 10, 8, 34⟩,
  ⟨265, 8, 10, 8, 34⟩,
  ⟨265, 9, 10, 10, 44⟩,
  ⟨265, 256, 8, 12, 32⟩,
  ⟨265, 257, 8, 12, 42⟩,
  ⟨265, 264, 8, 12, 42⟩,
  ⟨265, 265, 0, 12, 36⟩,
  ⟨266, 2, 10, 8, 34⟩,
  ⟨266, 8, 10, 8, 34⟩,
  ⟨266, 10, 10, 10, 44⟩,
  ⟨266, 256, 8, 12, 32⟩,
  ⟨266, 258, 8, 12, 42⟩,
  ⟨266, 264, 8, 12, 42⟩,
  ⟨266, 266, 0, 12, 36⟩,
  ⟨267, 1, 10, 8, 42⟩,
  ⟨267, 2, 10, 8, 42⟩,
  ⟨267, 8, 10, 6, 40⟩,
  ⟨267, 9, 10, 8, 62⟩,
  ⟨267, 10, 10, 8, 62⟩,
  ⟨267, 256, 8, 10, 40⟩,
  ⟨267, 257, 8, 10, 58⟩,
  ⟨267, 258, 8, 10, 58⟩,
  ⟨267, 264, 8, 10, 58⟩,
  ⟨267, 265, 8, 10, 62⟩,
  ⟨267, 266, 8, 10, 62⟩,
  ⟨268, 4, 10, 10, 32⟩,
  ⟨268, 8, 10, 10, 32⟩,
  ⟨268, 256, 10, 10, 32⟩,
  ⟨268, 260, 8, 12, 44⟩,
  ⟨268, 264, 8, 12, 44⟩,
  ⟨269, 1, 10, 6, 40⟩,
  ⟨269, 4, 10, 8, 42⟩,
  ⟨269, 5, 10, 8, 62⟩,
  ⟨269, 8, 10, 8, 42⟩,
  ⟨269, 9, 10, 8, 62⟩,
  ⟨269, 256, 8, 10, 40⟩,
  ⟨269, 257, 8, 10, 58⟩,
  ⟨269, 260, 8, 10, 58⟩,
  ⟨269, 261, 8, 10, 62⟩,
  ⟨269, 264, 8, 10, 58⟩,
  ⟨269, 265, 8, 10, 62⟩]

theorem erdos1011PriceS9A6L5EdgeRange256Keys : erdos1011PriceS9A6L5EdgeRange256Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange256Domain 256 14 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange256Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange256Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange256 {R J : Nat}
    (hR : 256 ≤ R ∧ R < 270) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange256Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange256Keys erdos1011PriceS9A6L5EdgeRange256Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange256
