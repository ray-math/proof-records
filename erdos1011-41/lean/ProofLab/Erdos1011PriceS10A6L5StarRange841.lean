import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange841Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange841Table : List Erdos1011PriceWitness := [
  ⟨841, 1, 10, 6, 48⟩,
  ⟨841, 8, 10, 6, 48⟩,
  ⟨841, 9, 8, 8, 76⟩,
  ⟨841, 64, 8, 10, 50⟩,
  ⟨841, 65, 8, 10, 76⟩,
  ⟨841, 72, 8, 10, 76⟩,
  ⟨841, 73, 8, 10, 86⟩,
  ⟨841, 256, 8, 10, 50⟩,
  ⟨841, 257, 8, 10, 76⟩,
  ⟨841, 264, 8, 10, 76⟩,
  ⟨841, 265, 8, 10, 86⟩,
  ⟨841, 320, 8, 10, 76⟩,
  ⟨841, 321, 8, 10, 88⟩,
  ⟨841, 328, 8, 10, 88⟩,
  ⟨841, 329, 8, 12, 84⟩,
  ⟨841, 512, 8, 10, 50⟩,
  ⟨841, 513, 8, 10, 76⟩,
  ⟨841, 520, 8, 10, 76⟩,
  ⟨841, 521, 8, 10, 86⟩,
  ⟨841, 576, 8, 10, 76⟩,
  ⟨841, 577, 8, 10, 88⟩,
  ⟨841, 584, 8, 10, 88⟩,
  ⟨841, 585, 8, 12, 84⟩,
  ⟨841, 768, 8, 10, 76⟩,
  ⟨841, 769, 8, 10, 88⟩,
  ⟨841, 776, 8, 10, 88⟩,
  ⟨841, 777, 8, 12, 84⟩,
  ⟨841, 832, 6, 12, 76⟩,
  ⟨841, 833, 4, 12, 74⟩,
  ⟨841, 840, 4, 12, 74⟩,
  ⟨841, 841, 0, 12, 60⟩,
  ⟨842, 2, 10, 6, 48⟩,
  ⟨842, 8, 10, 6, 48⟩,
  ⟨842, 10, 8, 8, 76⟩,
  ⟨842, 64, 8, 10, 50⟩,
  ⟨842, 66, 8, 10, 76⟩,
  ⟨842, 72, 8, 10, 76⟩,
  ⟨842, 74, 8, 10, 86⟩,
  ⟨842, 256, 8, 10, 50⟩,
  ⟨842, 258, 8, 10, 76⟩,
  ⟨842, 264, 8, 10, 76⟩,
  ⟨842, 266, 8, 10, 86⟩,
  ⟨842, 320, 8, 10, 76⟩,
  ⟨842, 322, 8, 10, 88⟩,
  ⟨842, 328, 8, 10, 88⟩,
  ⟨842, 330, 8, 12, 84⟩,
  ⟨842, 512, 8, 10, 50⟩,
  ⟨842, 514, 8, 10, 76⟩,
  ⟨842, 520, 8, 10, 76⟩,
  ⟨842, 522, 8, 10, 86⟩,
  ⟨842, 576, 8, 10, 76⟩,
  ⟨842, 578, 8, 10, 88⟩,
  ⟨842, 584, 8, 10, 88⟩,
  ⟨842, 586, 8, 12, 84⟩,
  ⟨842, 768, 8, 10, 76⟩,
  ⟨842, 770, 8, 10, 88⟩,
  ⟨842, 776, 8, 10, 88⟩,
  ⟨842, 778, 8, 12, 84⟩,
  ⟨842, 832, 6, 12, 76⟩,
  ⟨842, 834, 4, 12, 74⟩,
  ⟨842, 840, 4, 12, 74⟩,
  ⟨842, 842, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange841Keys : erdos1011PriceS10A6L5StarRange841Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange841Domain 841 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange841Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange841Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange841 {R J : Nat}
    (hR : 841 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange841Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange841Keys erdos1011PriceS10A6L5StarRange841Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange841
