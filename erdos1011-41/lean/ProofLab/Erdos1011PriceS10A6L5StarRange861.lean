import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange861Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange861Table : List Erdos1011PriceWitness := [
  ⟨861, 1, 6, 4, 52⟩,
  ⟨861, 4, 6, 4, 52⟩,
  ⟨861, 5, 6, 6, 84⟩,
  ⟨861, 8, 6, 6, 52⟩,
  ⟨861, 9, 6, 6, 84⟩,
  ⟨861, 16, 6, 6, 52⟩,
  ⟨861, 20, 6, 6, 84⟩,
  ⟨861, 64, 6, 6, 52⟩,
  ⟨861, 65, 6, 6, 84⟩,
  ⟨861, 68, 6, 6, 84⟩,
  ⟨861, 69, 6, 8, 106⟩,
  ⟨861, 72, 6, 8, 84⟩,
  ⟨861, 73, 6, 8, 106⟩,
  ⟨861, 80, 6, 8, 84⟩,
  ⟨861, 84, 6, 8, 106⟩,
  ⟨861, 256, 6, 6, 52⟩,
  ⟨861, 257, 6, 6, 84⟩,
  ⟨861, 260, 6, 6, 84⟩,
  ⟨861, 261, 6, 8, 106⟩,
  ⟨861, 264, 6, 8, 84⟩,
  ⟨861, 265, 6, 8, 106⟩,
  ⟨861, 272, 6, 8, 84⟩,
  ⟨861, 276, 6, 8, 106⟩,
  ⟨861, 320, 6, 8, 84⟩,
  ⟨861, 321, 6, 8, 106⟩,
  ⟨861, 324, 6, 8, 106⟩,
  ⟨861, 325, 5, 10, 120⟩,
  ⟨861, 328, 4, 10, 106⟩,
  ⟨861, 329, 4, 10, 116⟩,
  ⟨861, 336, 4, 10, 106⟩,
  ⟨861, 340, 4, 10, 116⟩,
  ⟨861, 512, 6, 6, 52⟩,
  ⟨861, 513, 6, 6, 84⟩,
  ⟨861, 516, 6, 6, 84⟩,
  ⟨861, 517, 6, 8, 106⟩,
  ⟨861, 520, 6, 8, 84⟩,
  ⟨861, 521, 6, 8, 106⟩,
  ⟨861, 528, 6, 8, 84⟩,
  ⟨861, 532, 6, 8, 106⟩,
  ⟨861, 576, 6, 8, 84⟩,
  ⟨861, 577, 6, 8, 106⟩,
  ⟨861, 580, 6, 8, 106⟩,
  ⟨861, 581, 5, 10, 120⟩,
  ⟨861, 584, 4, 10, 106⟩,
  ⟨861, 585, 4, 10, 116⟩,
  ⟨861, 592, 4, 10, 106⟩,
  ⟨861, 596, 4, 10, 116⟩,
  ⟨861, 768, 6, 8, 84⟩,
  ⟨861, 769, 6, 8, 106⟩,
  ⟨861, 772, 6, 8, 106⟩,
  ⟨861, 773, 5, 10, 120⟩,
  ⟨861, 776, 4, 10, 106⟩,
  ⟨861, 777, 4, 10, 116⟩,
  ⟨861, 784, 4, 10, 106⟩,
  ⟨861, 788, 4, 10, 116⟩,
  ⟨861, 832, 4, 10, 104⟩,
  ⟨861, 833, 4, 10, 114⟩,
  ⟨861, 836, 4, 10, 114⟩,
  ⟨861, 837, 4, 12, 120⟩,
  ⟨861, 840, 4, 12, 110⟩,
  ⟨861, 841, 4, 12, 112⟩,
  ⟨861, 848, 4, 12, 110⟩,
  ⟨861, 852, 4, 12, 112⟩]

theorem erdos1011PriceS10A6L5StarRange861Keys : erdos1011PriceS10A6L5StarRange861Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange861Domain 861 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange861Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange861Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange861 {R J : Nat}
    (hR : 861 ≤ R ∧ R < 862) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange861Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange861Keys erdos1011PriceS10A6L5StarRange861Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange861
