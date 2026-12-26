import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange62Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange62Table : List Erdos1011PriceWitness := [
  ⟨62, 2, 10, 8, 56⟩,
  ⟨62, 4, 10, 10, 56⟩,
  ⟨62, 8, 10, 10, 56⟩,
  ⟨62, 10, 10, 10, 88⟩,
  ⟨62, 16, 10, 8, 56⟩,
  ⟨62, 18, 10, 10, 88⟩,
  ⟨62, 20, 10, 10, 88⟩,
  ⟨62, 32, 10, 10, 56⟩,
  ⟨62, 34, 10, 10, 88⟩,
  ⟨62, 36, 10, 12, 86⟩,
  ⟨62, 40, 10, 12, 86⟩,
  ⟨62, 42, 10, 12, 98⟩,
  ⟨62, 48, 10, 10, 88⟩,
  ⟨62, 50, 10, 12, 100⟩,
  ⟨62, 52, 10, 12, 98⟩,
  ⟨63, 1, 8, 8, 60⟩,
  ⟨63, 2, 8, 8, 60⟩,
  ⟨63, 4, 8, 8, 60⟩,
  ⟨63, 5, 8, 10, 94⟩,
  ⟨63, 8, 8, 8, 60⟩,
  ⟨63, 9, 8, 10, 94⟩,
  ⟨63, 10, 8, 10, 94⟩,
  ⟨63, 16, 8, 8, 60⟩,
  ⟨63, 18, 8, 10, 94⟩,
  ⟨63, 20, 8, 10, 94⟩,
  ⟨63, 32, 8, 8, 60⟩,
  ⟨63, 33, 8, 10, 94⟩,
  ⟨63, 34, 8, 10, 94⟩,
  ⟨63, 36, 8, 10, 94⟩,
  ⟨63, 37, 8, 12, 114⟩,
  ⟨63, 40, 8, 10, 94⟩,
  ⟨63, 41, 8, 12, 114⟩,
  ⟨63, 42, 8, 12, 114⟩,
  ⟨63, 48, 8, 10, 94⟩,
  ⟨63, 50, 8, 12, 114⟩,
  ⟨63, 52, 8, 12, 114⟩,
  ⟨64, 64, 0, 12, 12⟩,
  ⟨65, 1, 10, 12, 54⟩,
  ⟨65, 64, 10, 12, 26⟩,
  ⟨65, 65, 0, 12, 24⟩,
  ⟨66, 2, 10, 12, 54⟩,
  ⟨66, 64, 10, 12, 26⟩,
  ⟨66, 66, 0, 12, 24⟩,
  ⟨67, 1, 10, 12, 50⟩,
  ⟨67, 2, 10, 12, 50⟩,
  ⟨67, 64, 10, 12, 40⟩,
  ⟨67, 65, 10, 12, 48⟩,
  ⟨67, 66, 10, 12, 48⟩,
  ⟨68, 4, 10, 12, 54⟩,
  ⟨68, 64, 10, 12, 26⟩,
  ⟨68, 68, 0, 12, 24⟩,
  ⟨69, 1, 10, 10, 56⟩,
  ⟨69, 4, 10, 10, 56⟩,
  ⟨69, 5, 10, 12, 66⟩,
  ⟨69, 64, 10, 12, 36⟩,
  ⟨69, 65, 10, 12, 46⟩,
  ⟨69, 68, 10, 12, 46⟩,
  ⟨69, 69, 0, 12, 36⟩,
  ⟨70, 2, 10, 12, 50⟩,
  ⟨70, 4, 10, 12, 50⟩,
  ⟨70, 64, 10, 12, 40⟩,
  ⟨70, 66, 10, 12, 48⟩,
  ⟨70, 68, 10, 12, 48⟩,
  ⟨71, 1, 10, 10, 52⟩,
  ⟨71, 2, 10, 12, 50⟩,
  ⟨71, 4, 10, 10, 52⟩,
  ⟨71, 5, 10, 12, 72⟩,
  ⟨71, 64, 10, 12, 50⟩,
  ⟨71, 65, 10, 12, 70⟩,
  ⟨71, 66, 10, 12, 68⟩,
  ⟨71, 68, 10, 12, 70⟩,
  ⟨71, 69, 10, 12, 70⟩,
  ⟨72, 8, 10, 12, 54⟩,
  ⟨72, 64, 10, 12, 26⟩,
  ⟨72, 72, 0, 12, 24⟩]

theorem erdos1011PriceS10A6L5StarRange62Keys : erdos1011PriceS10A6L5StarRange62Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange62Domain 62 11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange62Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange62Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange62 {R J : Nat}
    (hR : 62 ≤ R ∧ R < 73) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange62Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange62Keys erdos1011PriceS10A6L5StarRange62Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange62
