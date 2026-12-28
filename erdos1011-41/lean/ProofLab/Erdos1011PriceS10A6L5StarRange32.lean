import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange32Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange32Table : List Erdos1011PriceWitness := [
  ⟨32, 32, 0, 12, 12⟩,
  ⟨33, 1, 10, 12, 54⟩,
  ⟨33, 32, 10, 12, 26⟩,
  ⟨33, 33, 0, 12, 24⟩,
  ⟨34, 2, 10, 12, 54⟩,
  ⟨34, 32, 10, 12, 26⟩,
  ⟨34, 34, 0, 12, 24⟩,
  ⟨35, 1, 10, 12, 50⟩,
  ⟨35, 2, 10, 12, 50⟩,
  ⟨35, 32, 10, 12, 40⟩,
  ⟨35, 33, 10, 12, 48⟩,
  ⟨35, 34, 10, 12, 48⟩,
  ⟨36, 4, 10, 12, 54⟩,
  ⟨36, 32, 10, 12, 26⟩,
  ⟨36, 36, 0, 12, 24⟩,
  ⟨37, 1, 10, 10, 56⟩,
  ⟨37, 4, 10, 10, 56⟩,
  ⟨37, 5, 10, 12, 66⟩,
  ⟨37, 32, 10, 12, 36⟩,
  ⟨37, 33, 10, 12, 46⟩,
  ⟨37, 36, 10, 12, 46⟩,
  ⟨37, 37, 0, 12, 36⟩,
  ⟨38, 2, 10, 12, 50⟩,
  ⟨38, 4, 10, 12, 50⟩,
  ⟨38, 32, 10, 12, 40⟩,
  ⟨38, 34, 10, 12, 48⟩,
  ⟨38, 36, 10, 12, 48⟩,
  ⟨39, 1, 10, 10, 52⟩,
  ⟨39, 2, 10, 12, 50⟩,
  ⟨39, 4, 10, 10, 52⟩,
  ⟨39, 5, 10, 12, 72⟩,
  ⟨39, 32, 10, 12, 50⟩,
  ⟨39, 33, 10, 12, 70⟩,
  ⟨39, 34, 10, 12, 68⟩,
  ⟨39, 36, 10, 12, 70⟩,
  ⟨39, 37, 10, 12, 70⟩,
  ⟨40, 8, 10, 12, 54⟩,
  ⟨40, 32, 10, 12, 26⟩,
  ⟨40, 40, 0, 12, 24⟩,
  ⟨41, 1, 10, 10, 56⟩,
  ⟨41, 8, 10, 10, 56⟩,
  ⟨41, 9, 10, 12, 66⟩,
  ⟨41, 32, 10, 12, 36⟩,
  ⟨41, 33, 10, 12, 46⟩,
  ⟨41, 40, 10, 12, 46⟩,
  ⟨41, 41, 0, 12, 36⟩,
  ⟨42, 2, 10, 10, 56⟩,
  ⟨42, 8, 10, 10, 56⟩,
  ⟨42, 10, 10, 12, 66⟩,
  ⟨42, 32, 10, 12, 36⟩,
  ⟨42, 34, 10, 12, 46⟩,
  ⟨42, 40, 10, 12, 46⟩,
  ⟨42, 42, 0, 12, 36⟩,
  ⟨43, 1, 10, 10, 56⟩,
  ⟨43, 2, 10, 10, 56⟩,
  ⟨43, 8, 10, 8, 56⟩,
  ⟨43, 9, 10, 10, 78⟩,
  ⟨43, 10, 10, 10, 78⟩,
  ⟨43, 32, 10, 12, 46⟩,
  ⟨43, 33, 10, 12, 66⟩,
  ⟨43, 34, 10, 12, 66⟩,
  ⟨43, 40, 10, 12, 68⟩,
  ⟨43, 41, 10, 12, 68⟩,
  ⟨43, 42, 10, 12, 68⟩,
  ⟨44, 4, 10, 12, 50⟩,
  ⟨44, 8, 10, 12, 50⟩,
  ⟨44, 32, 10, 12, 40⟩,
  ⟨44, 36, 10, 12, 48⟩,
  ⟨44, 40, 10, 12, 48⟩,
  ⟨45, 1, 10, 8, 56⟩,
  ⟨45, 4, 10, 10, 56⟩,
  ⟨45, 5, 10, 10, 78⟩,
  ⟨45, 8, 10, 10, 56⟩,
  ⟨45, 9, 10, 10, 78⟩,
  ⟨45, 32, 10, 12, 46⟩,
  ⟨45, 33, 10, 12, 68⟩,
  ⟨45, 36, 10, 12, 66⟩,
  ⟨45, 37, 10, 12, 68⟩,
  ⟨45, 40, 10, 12, 66⟩,
  ⟨45, 41, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange32Keys : erdos1011PriceS10A6L5StarRange32Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange32Domain 32 14 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange32Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange32Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange32 {R J : Nat}
    (hR : 32 ≤ R ∧ R < 46) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange32Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange32Keys erdos1011PriceS10A6L5StarRange32Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange32
