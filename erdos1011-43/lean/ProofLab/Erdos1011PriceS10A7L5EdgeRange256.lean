import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange256Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange256Table : List Erdos1011PriceWitness := [
  ⟨256, 256, 0, 14, 14⟩,
  ⟨257, 1, 10, 12, 66⟩,
  ⟨257, 256, 10, 14, 28⟩,
  ⟨257, 257, 0, 14, 28⟩,
  ⟨258, 2, 10, 12, 66⟩,
  ⟨258, 256, 10, 14, 28⟩,
  ⟨258, 258, 0, 14, 28⟩,
  ⟨259, 1, 10, 12, 54⟩,
  ⟨259, 2, 10, 12, 54⟩,
  ⟨259, 256, 10, 12, 42⟩,
  ⟨259, 257, 10, 14, 52⟩,
  ⟨259, 258, 10, 14, 52⟩,
  ⟨260, 4, 10, 12, 66⟩,
  ⟨260, 256, 10, 14, 28⟩,
  ⟨260, 260, 0, 14, 28⟩,
  ⟨261, 1, 10, 10, 64⟩,
  ⟨261, 4, 10, 10, 64⟩,
  ⟨261, 5, 10, 12, 74⟩,
  ⟨261, 256, 10, 14, 38⟩,
  ⟨261, 257, 10, 14, 50⟩,
  ⟨261, 260, 10, 14, 50⟩,
  ⟨261, 261, 0, 14, 42⟩,
  ⟨262, 2, 10, 12, 54⟩,
  ⟨262, 4, 10, 12, 54⟩,
  ⟨262, 256, 10, 12, 42⟩,
  ⟨262, 258, 10, 14, 52⟩,
  ⟨262, 260, 10, 14, 52⟩,
  ⟨263, 1, 10, 10, 52⟩,
  ⟨263, 2, 10, 12, 50⟩,
  ⟨263, 4, 10, 10, 52⟩,
  ⟨263, 5, 10, 12, 72⟩,
  ⟨263, 256, 10, 12, 50⟩,
  ⟨263, 257, 10, 12, 72⟩,
  ⟨263, 258, 10, 12, 72⟩,
  ⟨263, 260, 10, 12, 72⟩,
  ⟨263, 261, 10, 12, 76⟩,
  ⟨264, 8, 10, 12, 66⟩,
  ⟨264, 256, 10, 14, 28⟩,
  ⟨264, 264, 0, 14, 28⟩,
  ⟨265, 1, 10, 10, 64⟩,
  ⟨265, 8, 10, 10, 64⟩,
  ⟨265, 9, 10, 12, 74⟩,
  ⟨265, 256, 10, 14, 38⟩,
  ⟨265, 257, 10, 14, 50⟩,
  ⟨265, 264, 10, 14, 50⟩,
  ⟨265, 265, 0, 14, 42⟩,
  ⟨266, 2, 10, 10, 64⟩,
  ⟨266, 8, 10, 10, 64⟩,
  ⟨266, 10, 10, 12, 74⟩,
  ⟨266, 256, 10, 14, 38⟩,
  ⟨266, 258, 10, 14, 50⟩,
  ⟨266, 264, 10, 14, 50⟩,
  ⟨266, 266, 0, 14, 42⟩,
  ⟨267, 1, 10, 10, 60⟩,
  ⟨267, 2, 10, 10, 60⟩,
  ⟨267, 8, 10, 8, 60⟩,
  ⟨267, 9, 10, 10, 82⟩,
  ⟨267, 10, 10, 10, 82⟩,
  ⟨267, 256, 10, 12, 48⟩,
  ⟨267, 257, 10, 12, 70⟩,
  ⟨267, 258, 10, 12, 70⟩,
  ⟨267, 264, 10, 12, 70⟩,
  ⟨267, 265, 10, 12, 74⟩,
  ⟨267, 266, 10, 12, 74⟩,
  ⟨268, 4, 10, 12, 54⟩,
  ⟨268, 8, 10, 12, 54⟩,
  ⟨268, 256, 10, 12, 42⟩,
  ⟨268, 260, 10, 14, 52⟩,
  ⟨268, 264, 10, 14, 52⟩,
  ⟨269, 1, 10, 8, 60⟩,
  ⟨269, 4, 10, 10, 60⟩,
  ⟨269, 5, 10, 10, 82⟩,
  ⟨269, 8, 10, 10, 60⟩,
  ⟨269, 9, 10, 10, 82⟩,
  ⟨269, 256, 10, 12, 48⟩,
  ⟨269, 257, 10, 12, 70⟩,
  ⟨269, 260, 10, 12, 70⟩,
  ⟨269, 261, 10, 12, 74⟩,
  ⟨269, 264, 10, 12, 70⟩,
  ⟨269, 265, 10, 12, 74⟩]

theorem erdos1011PriceS10A7L5EdgeRange256Keys : erdos1011PriceS10A7L5EdgeRange256Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange256Domain 256 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange256Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange256Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange256 {R J : Nat}
    (hR : 256 ≤ R ∧ R < 270) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange256Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange256Keys erdos1011PriceS10A7L5EdgeRange256Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange256
