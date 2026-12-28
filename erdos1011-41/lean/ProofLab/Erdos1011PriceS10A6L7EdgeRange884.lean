import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange884Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange884Table : List Erdos1011PriceWitness := [
  ⟨884, 4, 8, 4, 46⟩,
  ⟨884, 16, 8, 6, 46⟩,
  ⟨884, 20, 6, 6, 76⟩,
  ⟨884, 32, 6, 8, 48⟩,
  ⟨884, 36, 6, 8, 74⟩,
  ⟨884, 64, 8, 6, 48⟩,
  ⟨884, 68, 6, 6, 74⟩,
  ⟨884, 80, 6, 6, 76⟩,
  ⟨884, 84, 6, 8, 90⟩,
  ⟨884, 256, 6, 8, 48⟩,
  ⟨884, 260, 6, 8, 74⟩,
  ⟨884, 272, 6, 8, 74⟩,
  ⟨884, 276, 6, 8, 90⟩,
  ⟨884, 288, 6, 8, 74⟩,
  ⟨884, 292, 6, 8, 90⟩,
  ⟨884, 320, 6, 8, 74⟩,
  ⟨884, 324, 6, 8, 88⟩,
  ⟨884, 336, 6, 8, 90⟩,
  ⟨884, 340, 6, 8, 96⟩,
  ⟨884, 512, 6, 8, 48⟩,
  ⟨884, 516, 6, 8, 74⟩,
  ⟨884, 528, 6, 8, 74⟩,
  ⟨884, 532, 6, 8, 90⟩,
  ⟨884, 544, 6, 8, 74⟩,
  ⟨884, 548, 6, 8, 90⟩,
  ⟨884, 576, 6, 8, 74⟩,
  ⟨884, 580, 6, 8, 88⟩,
  ⟨884, 592, 6, 8, 90⟩,
  ⟨884, 596, 6, 8, 96⟩,
  ⟨884, 768, 6, 8, 74⟩,
  ⟨884, 772, 6, 8, 90⟩,
  ⟨884, 784, 6, 10, 90⟩,
  ⟨884, 788, 6, 10, 96⟩,
  ⟨884, 800, 4, 10, 86⟩,
  ⟨884, 804, 4, 10, 92⟩,
  ⟨884, 832, 6, 10, 90⟩,
  ⟨884, 836, 6, 10, 94⟩,
  ⟨884, 848, 4, 10, 96⟩,
  ⟨884, 852, 6, 10, 92⟩]

theorem erdos1011PriceS10A6L7EdgeRange884Keys : erdos1011PriceS10A6L7EdgeRange884Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange884Domain 884 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange884Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange884Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange884 {R J : Nat}
    (hR : 884 ≤ R ∧ R < 885) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange884Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange884Keys erdos1011PriceS10A6L7EdgeRange884Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange884
