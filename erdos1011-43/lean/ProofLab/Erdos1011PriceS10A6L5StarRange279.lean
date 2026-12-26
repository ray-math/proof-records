import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange279Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange279Table : List Erdos1011PriceWitness := [
  ⟨279, 1, 10, 10, 56⟩,
  ⟨279, 2, 10, 10, 56⟩,
  ⟨279, 4, 10, 8, 56⟩,
  ⟨279, 5, 10, 10, 88⟩,
  ⟨279, 16, 10, 8, 56⟩,
  ⟨279, 18, 10, 10, 88⟩,
  ⟨279, 20, 10, 10, 88⟩,
  ⟨279, 256, 10, 10, 56⟩,
  ⟨279, 257, 10, 12, 86⟩,
  ⟨279, 258, 10, 12, 86⟩,
  ⟨279, 260, 10, 10, 88⟩,
  ⟨279, 261, 10, 12, 98⟩,
  ⟨279, 272, 10, 10, 88⟩,
  ⟨279, 274, 10, 12, 98⟩,
  ⟨279, 276, 10, 12, 100⟩,
  ⟨280, 8, 10, 12, 50⟩,
  ⟨280, 16, 10, 12, 50⟩,
  ⟨280, 256, 10, 12, 40⟩,
  ⟨280, 264, 10, 12, 48⟩,
  ⟨280, 272, 10, 12, 48⟩,
  ⟨281, 1, 10, 10, 52⟩,
  ⟨281, 8, 10, 10, 52⟩,
  ⟨281, 9, 10, 12, 72⟩,
  ⟨281, 16, 10, 12, 50⟩,
  ⟨281, 256, 10, 12, 50⟩,
  ⟨281, 257, 10, 12, 70⟩,
  ⟨281, 264, 10, 12, 70⟩,
  ⟨281, 265, 10, 12, 70⟩,
  ⟨281, 272, 10, 12, 68⟩,
  ⟨282, 2, 10, 8, 56⟩,
  ⟨282, 8, 10, 10, 56⟩,
  ⟨282, 10, 10, 10, 78⟩,
  ⟨282, 16, 10, 10, 56⟩,
  ⟨282, 18, 10, 10, 78⟩,
  ⟨282, 256, 10, 12, 46⟩,
  ⟨282, 258, 10, 12, 68⟩,
  ⟨282, 264, 10, 12, 66⟩,
  ⟨282, 266, 10, 12, 68⟩,
  ⟨282, 272, 10, 12, 66⟩,
  ⟨282, 274, 10, 12, 68⟩,
  ⟨283, 1, 10, 10, 56⟩,
  ⟨283, 2, 10, 8, 56⟩,
  ⟨283, 8, 10, 8, 56⟩,
  ⟨283, 9, 10, 10, 88⟩,
  ⟨283, 10, 10, 10, 88⟩,
  ⟨283, 16, 10, 10, 56⟩,
  ⟨283, 18, 10, 10, 88⟩,
  ⟨283, 256, 10, 10, 56⟩,
  ⟨283, 257, 10, 12, 86⟩,
  ⟨283, 258, 10, 10, 88⟩,
  ⟨283, 264, 10, 10, 88⟩,
  ⟨283, 265, 10, 12, 98⟩,
  ⟨283, 266, 10, 12, 100⟩,
  ⟨283, 272, 10, 12, 86⟩,
  ⟨283, 274, 10, 12, 98⟩,
  ⟨284, 4, 10, 10, 52⟩,
  ⟨284, 8, 10, 12, 50⟩,
  ⟨284, 16, 10, 10, 52⟩,
  ⟨284, 20, 10, 12, 72⟩,
  ⟨284, 256, 10, 12, 50⟩,
  ⟨284, 260, 10, 12, 70⟩,
  ⟨284, 264, 10, 12, 68⟩,
  ⟨284, 272, 10, 12, 70⟩,
  ⟨284, 276, 10, 12, 70⟩,
  ⟨285, 1, 10, 8, 56⟩,
  ⟨285, 4, 10, 8, 56⟩,
  ⟨285, 5, 10, 10, 88⟩,
  ⟨285, 8, 10, 10, 56⟩,
  ⟨285, 9, 10, 10, 88⟩,
  ⟨285, 16, 10, 10, 56⟩,
  ⟨285, 20, 10, 10, 88⟩,
  ⟨285, 256, 10, 10, 56⟩,
  ⟨285, 257, 10, 10, 88⟩,
  ⟨285, 260, 10, 10, 88⟩,
  ⟨285, 261, 10, 12, 100⟩,
  ⟨285, 264, 10, 12, 86⟩,
  ⟨285, 265, 10, 12, 98⟩,
  ⟨285, 272, 10, 12, 86⟩,
  ⟨285, 276, 10, 12, 98⟩]

theorem erdos1011PriceS10A6L5StarRange279Keys : erdos1011PriceS10A6L5StarRange279Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange279Domain 279 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange279Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange279Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange279 {R J : Nat}
    (hR : 279 ≤ R ∧ R < 286) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange279Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange279Keys erdos1011PriceS10A6L5StarRange279Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange279
