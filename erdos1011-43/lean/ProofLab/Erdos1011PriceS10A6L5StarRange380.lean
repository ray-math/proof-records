import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange380Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange380Table : List Erdos1011PriceWitness := [
  ⟨380, 4, 8, 6, 48⟩,
  ⟨380, 8, 8, 8, 48⟩,
  ⟨380, 16, 8, 6, 48⟩,
  ⟨380, 20, 6, 8, 80⟩,
  ⟨380, 32, 8, 8, 48⟩,
  ⟨380, 36, 6, 8, 80⟩,
  ⟨380, 40, 6, 8, 80⟩,
  ⟨380, 48, 6, 8, 80⟩,
  ⟨380, 52, 6, 8, 96⟩,
  ⟨380, 64, 8, 8, 48⟩,
  ⟨380, 68, 6, 8, 80⟩,
  ⟨380, 72, 6, 8, 80⟩,
  ⟨380, 80, 6, 8, 80⟩,
  ⟨380, 84, 6, 8, 96⟩,
  ⟨380, 96, 6, 8, 80⟩,
  ⟨380, 100, 6, 10, 96⟩,
  ⟨380, 104, 6, 10, 96⟩,
  ⟨380, 112, 6, 10, 96⟩,
  ⟨380, 116, 6, 10, 102⟩,
  ⟨380, 256, 8, 8, 48⟩,
  ⟨380, 260, 6, 8, 80⟩,
  ⟨380, 264, 6, 8, 80⟩,
  ⟨380, 272, 6, 8, 80⟩,
  ⟨380, 276, 6, 8, 96⟩,
  ⟨380, 288, 6, 8, 80⟩,
  ⟨380, 292, 6, 10, 96⟩,
  ⟨380, 296, 6, 10, 96⟩,
  ⟨380, 304, 6, 10, 96⟩,
  ⟨380, 308, 6, 10, 102⟩,
  ⟨380, 320, 6, 8, 80⟩,
  ⟨380, 324, 6, 10, 96⟩,
  ⟨380, 328, 6, 10, 96⟩,
  ⟨380, 336, 6, 10, 96⟩,
  ⟨380, 340, 6, 10, 102⟩,
  ⟨380, 352, 6, 10, 96⟩,
  ⟨380, 356, 6, 12, 102⟩,
  ⟨380, 360, 4, 12, 100⟩,
  ⟨380, 368, 6, 12, 102⟩,
  ⟨380, 372, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange380Keys : erdos1011PriceS10A6L5StarRange380Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange380Domain 380 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange380Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange380Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange380 {R J : Nat}
    (hR : 380 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange380Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange380Keys erdos1011PriceS10A6L5StarRange380Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange380
