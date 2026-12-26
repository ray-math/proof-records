import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange256Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange256Table : List Erdos1011PriceWitness := [
  ⟨256, 256, 0, 12, 12⟩,
  ⟨257, 1, 10, 12, 54⟩,
  ⟨257, 256, 10, 12, 26⟩,
  ⟨257, 257, 0, 12, 24⟩,
  ⟨258, 2, 10, 12, 54⟩,
  ⟨258, 256, 10, 12, 26⟩,
  ⟨258, 258, 0, 12, 24⟩,
  ⟨259, 1, 10, 12, 50⟩,
  ⟨259, 2, 10, 12, 50⟩,
  ⟨259, 256, 10, 12, 40⟩,
  ⟨259, 257, 10, 12, 48⟩,
  ⟨259, 258, 10, 12, 48⟩,
  ⟨260, 4, 10, 12, 54⟩,
  ⟨260, 256, 10, 12, 26⟩,
  ⟨260, 260, 0, 12, 24⟩,
  ⟨261, 1, 10, 10, 56⟩,
  ⟨261, 4, 10, 10, 56⟩,
  ⟨261, 5, 10, 12, 66⟩,
  ⟨261, 256, 10, 12, 36⟩,
  ⟨261, 257, 10, 12, 46⟩,
  ⟨261, 260, 10, 12, 46⟩,
  ⟨261, 261, 0, 12, 36⟩,
  ⟨262, 2, 10, 12, 50⟩,
  ⟨262, 4, 10, 12, 50⟩,
  ⟨262, 256, 10, 12, 40⟩,
  ⟨262, 258, 10, 12, 48⟩,
  ⟨262, 260, 10, 12, 48⟩,
  ⟨263, 1, 10, 10, 52⟩,
  ⟨263, 2, 10, 12, 50⟩,
  ⟨263, 4, 10, 10, 52⟩,
  ⟨263, 5, 10, 12, 72⟩,
  ⟨263, 256, 10, 12, 50⟩,
  ⟨263, 257, 10, 12, 70⟩,
  ⟨263, 258, 10, 12, 68⟩,
  ⟨263, 260, 10, 12, 70⟩,
  ⟨263, 261, 10, 12, 70⟩,
  ⟨264, 8, 10, 12, 54⟩,
  ⟨264, 256, 10, 12, 26⟩,
  ⟨264, 264, 0, 12, 24⟩,
  ⟨265, 1, 10, 10, 56⟩,
  ⟨265, 8, 10, 10, 56⟩,
  ⟨265, 9, 10, 12, 66⟩,
  ⟨265, 256, 10, 12, 36⟩,
  ⟨265, 257, 10, 12, 46⟩,
  ⟨265, 264, 10, 12, 46⟩,
  ⟨265, 265, 0, 12, 36⟩,
  ⟨266, 2, 10, 10, 56⟩,
  ⟨266, 8, 10, 10, 56⟩,
  ⟨266, 10, 10, 12, 66⟩,
  ⟨266, 256, 10, 12, 36⟩,
  ⟨266, 258, 10, 12, 46⟩,
  ⟨266, 264, 10, 12, 46⟩,
  ⟨266, 266, 0, 12, 36⟩,
  ⟨267, 1, 10, 10, 56⟩,
  ⟨267, 2, 10, 10, 56⟩,
  ⟨267, 8, 10, 8, 56⟩,
  ⟨267, 9, 10, 10, 78⟩,
  ⟨267, 10, 10, 10, 78⟩,
  ⟨267, 256, 10, 12, 46⟩,
  ⟨267, 257, 10, 12, 66⟩,
  ⟨267, 258, 10, 12, 66⟩,
  ⟨267, 264, 10, 12, 68⟩,
  ⟨267, 265, 10, 12, 68⟩,
  ⟨267, 266, 10, 12, 68⟩,
  ⟨268, 4, 10, 12, 50⟩,
  ⟨268, 8, 10, 12, 50⟩,
  ⟨268, 256, 10, 12, 40⟩,
  ⟨268, 260, 10, 12, 48⟩,
  ⟨268, 264, 10, 12, 48⟩,
  ⟨269, 1, 10, 8, 56⟩,
  ⟨269, 4, 10, 10, 56⟩,
  ⟨269, 5, 10, 10, 78⟩,
  ⟨269, 8, 10, 10, 56⟩,
  ⟨269, 9, 10, 10, 78⟩,
  ⟨269, 256, 10, 12, 46⟩,
  ⟨269, 257, 10, 12, 68⟩,
  ⟨269, 260, 10, 12, 66⟩,
  ⟨269, 261, 10, 12, 68⟩,
  ⟨269, 264, 10, 12, 66⟩,
  ⟨269, 265, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange256Keys : erdos1011PriceS10A6L5StarRange256Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange256Domain 256 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange256Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange256Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange256 {R J : Nat}
    (hR : 256 ≤ R ∧ R < 270) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange256Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange256Keys erdos1011PriceS10A6L5StarRange256Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange256
