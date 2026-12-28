import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange136Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange136Table : List Erdos1011PriceWitness := [
  ⟨136, 8, 10, 12, 54⟩,
  ⟨136, 128, 10, 12, 26⟩,
  ⟨136, 136, 0, 12, 24⟩,
  ⟨137, 1, 10, 10, 56⟩,
  ⟨137, 8, 10, 10, 56⟩,
  ⟨137, 9, 10, 12, 66⟩,
  ⟨137, 128, 10, 12, 36⟩,
  ⟨137, 129, 10, 12, 46⟩,
  ⟨137, 136, 10, 12, 46⟩,
  ⟨137, 137, 0, 12, 36⟩,
  ⟨138, 2, 10, 10, 56⟩,
  ⟨138, 8, 10, 10, 56⟩,
  ⟨138, 10, 10, 12, 66⟩,
  ⟨138, 128, 10, 12, 36⟩,
  ⟨138, 130, 10, 12, 46⟩,
  ⟨138, 136, 10, 12, 46⟩,
  ⟨138, 138, 0, 12, 36⟩,
  ⟨139, 1, 10, 10, 56⟩,
  ⟨139, 2, 10, 10, 56⟩,
  ⟨139, 8, 10, 8, 56⟩,
  ⟨139, 9, 10, 10, 78⟩,
  ⟨139, 10, 10, 10, 78⟩,
  ⟨139, 128, 10, 12, 46⟩,
  ⟨139, 129, 10, 12, 66⟩,
  ⟨139, 130, 10, 12, 66⟩,
  ⟨139, 136, 10, 12, 68⟩,
  ⟨139, 137, 10, 12, 68⟩,
  ⟨139, 138, 10, 12, 68⟩,
  ⟨140, 4, 10, 12, 50⟩,
  ⟨140, 8, 10, 12, 50⟩,
  ⟨140, 128, 10, 12, 40⟩,
  ⟨140, 132, 10, 12, 48⟩,
  ⟨140, 136, 10, 12, 48⟩,
  ⟨141, 1, 10, 8, 56⟩,
  ⟨141, 4, 10, 10, 56⟩,
  ⟨141, 5, 10, 10, 78⟩,
  ⟨141, 8, 10, 10, 56⟩,
  ⟨141, 9, 10, 10, 78⟩,
  ⟨141, 128, 10, 12, 46⟩,
  ⟨141, 129, 10, 12, 68⟩,
  ⟨141, 132, 10, 12, 66⟩,
  ⟨141, 133, 10, 12, 68⟩,
  ⟨141, 136, 10, 12, 66⟩,
  ⟨141, 137, 10, 12, 68⟩,
  ⟨142, 2, 10, 10, 52⟩,
  ⟨142, 4, 10, 12, 50⟩,
  ⟨142, 8, 10, 10, 52⟩,
  ⟨142, 10, 10, 12, 72⟩,
  ⟨142, 128, 10, 12, 50⟩,
  ⟨142, 130, 10, 12, 70⟩,
  ⟨142, 132, 10, 12, 68⟩,
  ⟨142, 136, 10, 12, 70⟩,
  ⟨142, 138, 10, 12, 70⟩,
  ⟨143, 1, 10, 8, 56⟩,
  ⟨143, 2, 10, 10, 56⟩,
  ⟨143, 4, 10, 10, 56⟩,
  ⟨143, 5, 10, 10, 88⟩,
  ⟨143, 8, 10, 8, 56⟩,
  ⟨143, 9, 10, 10, 88⟩,
  ⟨143, 10, 10, 10, 88⟩,
  ⟨143, 128, 10, 10, 56⟩,
  ⟨143, 129, 10, 10, 88⟩,
  ⟨143, 130, 10, 12, 86⟩,
  ⟨143, 132, 10, 12, 86⟩,
  ⟨143, 133, 10, 12, 98⟩,
  ⟨143, 136, 10, 10, 88⟩,
  ⟨143, 137, 10, 12, 100⟩,
  ⟨143, 138, 10, 12, 98⟩,
  ⟨144, 16, 10, 12, 54⟩,
  ⟨144, 128, 10, 12, 26⟩,
  ⟨144, 144, 0, 12, 24⟩,
  ⟨145, 1, 10, 12, 50⟩,
  ⟨145, 16, 10, 12, 50⟩,
  ⟨145, 128, 10, 12, 40⟩,
  ⟨145, 129, 10, 12, 48⟩,
  ⟨145, 144, 10, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange136Keys : erdos1011PriceS10A6L5StarRange136Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange136Domain 136 10 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange136Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange136Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange136 {R J : Nat}
    (hR : 136 ≤ R ∧ R < 146) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange136Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange136Keys erdos1011PriceS10A6L5StarRange136Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange136
