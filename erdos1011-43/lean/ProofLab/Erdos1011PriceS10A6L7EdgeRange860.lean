import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange860Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange860Table : List Erdos1011PriceWitness := [
  ⟨860, 4, 8, 6, 48⟩,
  ⟨860, 8, 6, 8, 48⟩,
  ⟨860, 16, 8, 6, 46⟩,
  ⟨860, 20, 6, 6, 76⟩,
  ⟨860, 64, 8, 4, 46⟩,
  ⟨860, 68, 6, 6, 74⟩,
  ⟨860, 72, 6, 8, 74⟩,
  ⟨860, 80, 6, 6, 76⟩,
  ⟨860, 84, 6, 8, 90⟩,
  ⟨860, 256, 6, 8, 48⟩,
  ⟨860, 260, 6, 8, 74⟩,
  ⟨860, 264, 6, 8, 74⟩,
  ⟨860, 272, 6, 8, 74⟩,
  ⟨860, 276, 6, 8, 90⟩,
  ⟨860, 320, 6, 8, 74⟩,
  ⟨860, 324, 6, 8, 88⟩,
  ⟨860, 328, 6, 8, 90⟩,
  ⟨860, 336, 6, 8, 90⟩,
  ⟨860, 340, 6, 8, 96⟩,
  ⟨860, 512, 6, 8, 48⟩,
  ⟨860, 516, 6, 8, 74⟩,
  ⟨860, 520, 6, 8, 74⟩,
  ⟨860, 528, 6, 8, 74⟩,
  ⟨860, 532, 6, 8, 90⟩,
  ⟨860, 576, 6, 8, 74⟩,
  ⟨860, 580, 6, 8, 88⟩,
  ⟨860, 584, 6, 8, 90⟩,
  ⟨860, 592, 6, 8, 90⟩,
  ⟨860, 596, 6, 8, 96⟩,
  ⟨860, 768, 6, 8, 74⟩,
  ⟨860, 772, 6, 10, 90⟩,
  ⟨860, 776, 4, 10, 86⟩,
  ⟨860, 784, 6, 10, 90⟩,
  ⟨860, 788, 4, 10, 96⟩,
  ⟨860, 832, 6, 8, 90⟩,
  ⟨860, 836, 6, 10, 94⟩,
  ⟨860, 840, 4, 10, 92⟩,
  ⟨860, 848, 6, 10, 96⟩,
  ⟨860, 852, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange860Keys : erdos1011PriceS10A6L7EdgeRange860Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange860Domain 860 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange860Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange860Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange860 {R J : Nat}
    (hR : 860 ≤ R ∧ R < 861) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange860Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange860Keys erdos1011PriceS10A6L7EdgeRange860Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange860
