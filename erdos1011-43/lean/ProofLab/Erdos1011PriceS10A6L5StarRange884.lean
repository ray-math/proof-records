import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange884Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange884Table : List Erdos1011PriceWitness := [
  ⟨884, 4, 8, 4, 46⟩,
  ⟨884, 16, 8, 4, 46⟩,
  ⟨884, 20, 6, 6, 76⟩,
  ⟨884, 32, 8, 8, 48⟩,
  ⟨884, 36, 6, 8, 76⟩,
  ⟨884, 48, 6, 8, 76⟩,
  ⟨884, 52, 6, 8, 90⟩,
  ⟨884, 64, 8, 8, 48⟩,
  ⟨884, 68, 6, 8, 76⟩,
  ⟨884, 80, 6, 8, 76⟩,
  ⟨884, 84, 6, 8, 90⟩,
  ⟨884, 96, 6, 8, 76⟩,
  ⟨884, 100, 6, 8, 92⟩,
  ⟨884, 112, 6, 8, 92⟩,
  ⟨884, 116, 6, 10, 96⟩,
  ⟨884, 256, 8, 8, 48⟩,
  ⟨884, 260, 6, 8, 76⟩,
  ⟨884, 272, 6, 8, 76⟩,
  ⟨884, 276, 6, 8, 90⟩,
  ⟨884, 288, 6, 8, 76⟩,
  ⟨884, 292, 6, 8, 92⟩,
  ⟨884, 304, 6, 8, 92⟩,
  ⟨884, 308, 6, 10, 96⟩,
  ⟨884, 320, 6, 8, 76⟩,
  ⟨884, 324, 6, 8, 92⟩,
  ⟨884, 336, 6, 8, 92⟩,
  ⟨884, 340, 6, 10, 96⟩,
  ⟨884, 352, 4, 10, 92⟩,
  ⟨884, 356, 4, 10, 98⟩,
  ⟨884, 368, 4, 10, 98⟩,
  ⟨884, 372, 6, 10, 94⟩,
  ⟨884, 512, 8, 8, 48⟩,
  ⟨884, 516, 6, 8, 76⟩,
  ⟨884, 528, 6, 8, 76⟩,
  ⟨884, 532, 6, 8, 90⟩,
  ⟨884, 544, 6, 8, 76⟩,
  ⟨884, 548, 6, 8, 92⟩,
  ⟨884, 560, 6, 8, 92⟩,
  ⟨884, 564, 6, 10, 96⟩,
  ⟨884, 576, 6, 8, 76⟩,
  ⟨884, 580, 6, 8, 92⟩,
  ⟨884, 592, 6, 8, 92⟩,
  ⟨884, 596, 6, 10, 96⟩,
  ⟨884, 608, 4, 10, 92⟩,
  ⟨884, 612, 4, 10, 98⟩,
  ⟨884, 624, 4, 10, 98⟩,
  ⟨884, 628, 6, 10, 94⟩,
  ⟨884, 768, 6, 8, 76⟩,
  ⟨884, 772, 6, 8, 92⟩,
  ⟨884, 784, 6, 8, 92⟩,
  ⟨884, 788, 6, 10, 96⟩,
  ⟨884, 800, 4, 10, 92⟩,
  ⟨884, 804, 4, 10, 98⟩,
  ⟨884, 816, 4, 10, 98⟩,
  ⟨884, 820, 6, 10, 94⟩,
  ⟨884, 832, 4, 10, 92⟩,
  ⟨884, 836, 4, 10, 98⟩,
  ⟨884, 848, 4, 10, 98⟩,
  ⟨884, 852, 6, 10, 94⟩,
  ⟨884, 864, 2, 12, 82⟩,
  ⟨884, 868, 0, 12, 76⟩,
  ⟨884, 880, 0, 12, 76⟩,
  ⟨884, 884, 0, 12, 72⟩]

theorem erdos1011PriceS10A6L5StarRange884Keys : erdos1011PriceS10A6L5StarRange884Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange884Domain 884 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange884Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange884Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange884 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 885) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange884Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange884Keys erdos1011PriceS10A6L5StarRange884Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange884
