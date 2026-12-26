import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange0Table : List Erdos1011PriceWitness := [
  ⟨1, 1, 0, 12, 12⟩,
  ⟨2, 2, 0, 12, 12⟩,
  ⟨3, 1, 10, 12, 44⟩,
  ⟨3, 2, 10, 12, 44⟩,
  ⟨4, 4, 0, 12, 12⟩,
  ⟨5, 1, 10, 12, 34⟩,
  ⟨5, 4, 10, 12, 34⟩,
  ⟨5, 5, 0, 12, 24⟩,
  ⟨6, 2, 10, 12, 44⟩,
  ⟨6, 4, 10, 12, 44⟩,
  ⟨7, 1, 10, 12, 66⟩,
  ⟨7, 2, 10, 12, 56⟩,
  ⟨7, 4, 10, 12, 66⟩,
  ⟨7, 5, 10, 12, 66⟩,
  ⟨8, 8, 0, 12, 12⟩,
  ⟨9, 1, 10, 12, 34⟩,
  ⟨9, 8, 10, 12, 34⟩,
  ⟨9, 9, 0, 12, 24⟩,
  ⟨10, 2, 10, 12, 34⟩,
  ⟨10, 8, 10, 12, 34⟩,
  ⟨10, 10, 0, 12, 24⟩,
  ⟨11, 1, 10, 12, 46⟩,
  ⟨11, 2, 10, 12, 46⟩,
  ⟨11, 8, 10, 10, 56⟩,
  ⟨11, 9, 10, 12, 56⟩,
  ⟨11, 10, 10, 12, 56⟩,
  ⟨12, 4, 10, 12, 44⟩,
  ⟨12, 8, 10, 12, 44⟩,
  ⟨13, 1, 10, 10, 56⟩,
  ⟨13, 4, 10, 12, 46⟩,
  ⟨13, 5, 10, 12, 56⟩,
  ⟨13, 8, 10, 12, 46⟩,
  ⟨13, 9, 10, 12, 56⟩,
  ⟨14, 2, 10, 12, 66⟩,
  ⟨14, 4, 10, 12, 56⟩,
  ⟨14, 8, 10, 12, 66⟩,
  ⟨14, 10, 10, 12, 66⟩,
  ⟨15, 1, 10, 10, 68⟩,
  ⟨15, 2, 10, 12, 58⟩,
  ⟨15, 4, 10, 12, 58⟩,
  ⟨15, 5, 10, 12, 78⟩,
  ⟨15, 8, 10, 10, 68⟩,
  ⟨15, 9, 10, 12, 88⟩,
  ⟨15, 10, 10, 12, 78⟩]

theorem erdos1011PriceS10A6L5StarRange0Keys : erdos1011PriceS10A6L5StarRange0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange0Domain 0 16 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange0 {R J : Nat}
    (hR : 0 ≤ R ∧ R < 16) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange0Keys erdos1011PriceS10A6L5StarRange0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange0
