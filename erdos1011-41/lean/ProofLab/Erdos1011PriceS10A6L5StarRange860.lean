import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange860Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange860Table : List Erdos1011PriceWitness := [
  ⟨860, 4, 8, 6, 48⟩,
  ⟨860, 8, 8, 8, 48⟩,
  ⟨860, 16, 8, 6, 48⟩,
  ⟨860, 20, 6, 8, 80⟩,
  ⟨860, 64, 8, 8, 48⟩,
  ⟨860, 68, 6, 8, 80⟩,
  ⟨860, 72, 6, 8, 80⟩,
  ⟨860, 80, 6, 8, 80⟩,
  ⟨860, 84, 6, 8, 96⟩,
  ⟨860, 256, 8, 8, 48⟩,
  ⟨860, 260, 6, 8, 80⟩,
  ⟨860, 264, 6, 8, 80⟩,
  ⟨860, 272, 6, 8, 80⟩,
  ⟨860, 276, 6, 8, 96⟩,
  ⟨860, 320, 6, 8, 80⟩,
  ⟨860, 324, 6, 10, 96⟩,
  ⟨860, 328, 6, 10, 96⟩,
  ⟨860, 336, 6, 10, 96⟩,
  ⟨860, 340, 6, 10, 102⟩,
  ⟨860, 512, 8, 8, 48⟩,
  ⟨860, 516, 6, 8, 80⟩,
  ⟨860, 520, 6, 8, 80⟩,
  ⟨860, 528, 6, 8, 80⟩,
  ⟨860, 532, 6, 8, 96⟩,
  ⟨860, 576, 6, 8, 80⟩,
  ⟨860, 580, 6, 10, 96⟩,
  ⟨860, 584, 6, 10, 96⟩,
  ⟨860, 592, 6, 10, 96⟩,
  ⟨860, 596, 6, 10, 102⟩,
  ⟨860, 768, 6, 8, 80⟩,
  ⟨860, 772, 6, 10, 96⟩,
  ⟨860, 776, 6, 10, 96⟩,
  ⟨860, 784, 6, 10, 96⟩,
  ⟨860, 788, 6, 10, 102⟩,
  ⟨860, 832, 6, 10, 96⟩,
  ⟨860, 836, 6, 12, 102⟩,
  ⟨860, 840, 4, 12, 100⟩,
  ⟨860, 848, 6, 12, 102⟩,
  ⟨860, 852, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange860Keys : erdos1011PriceS10A6L5StarRange860Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange860Domain 860 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange860Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange860Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange860 {R J : Nat}
    (hR : 860 ≤ R ∧ R < 861) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange860Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange860Keys erdos1011PriceS10A6L5StarRange860Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange860
