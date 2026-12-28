import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange713Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange713Table : List Erdos1011PriceWitness := [
  ⟨713, 1, 10, 6, 48⟩,
  ⟨713, 8, 10, 6, 48⟩,
  ⟨713, 9, 8, 8, 76⟩,
  ⟨713, 64, 8, 10, 50⟩,
  ⟨713, 65, 8, 10, 76⟩,
  ⟨713, 72, 8, 10, 76⟩,
  ⟨713, 73, 8, 10, 86⟩,
  ⟨713, 128, 8, 10, 50⟩,
  ⟨713, 129, 8, 10, 76⟩,
  ⟨713, 136, 8, 10, 76⟩,
  ⟨713, 137, 8, 10, 86⟩,
  ⟨713, 192, 8, 10, 76⟩,
  ⟨713, 193, 8, 10, 88⟩,
  ⟨713, 200, 8, 10, 88⟩,
  ⟨713, 201, 8, 12, 84⟩,
  ⟨713, 512, 8, 10, 50⟩,
  ⟨713, 513, 8, 10, 76⟩,
  ⟨713, 520, 8, 10, 76⟩,
  ⟨713, 521, 8, 10, 86⟩,
  ⟨713, 576, 8, 10, 76⟩,
  ⟨713, 577, 8, 10, 88⟩,
  ⟨713, 584, 8, 10, 88⟩,
  ⟨713, 585, 8, 12, 84⟩,
  ⟨713, 640, 8, 10, 76⟩,
  ⟨713, 641, 8, 10, 88⟩,
  ⟨713, 648, 8, 10, 88⟩,
  ⟨713, 649, 8, 12, 84⟩,
  ⟨713, 704, 6, 12, 76⟩,
  ⟨713, 705, 4, 12, 74⟩,
  ⟨713, 712, 4, 12, 74⟩,
  ⟨713, 713, 0, 12, 60⟩,
  ⟨714, 2, 10, 6, 48⟩,
  ⟨714, 8, 10, 6, 48⟩,
  ⟨714, 10, 8, 8, 76⟩,
  ⟨714, 64, 8, 10, 50⟩,
  ⟨714, 66, 8, 10, 76⟩,
  ⟨714, 72, 8, 10, 76⟩,
  ⟨714, 74, 8, 10, 86⟩,
  ⟨714, 128, 8, 10, 50⟩,
  ⟨714, 130, 8, 10, 76⟩,
  ⟨714, 136, 8, 10, 76⟩,
  ⟨714, 138, 8, 10, 86⟩,
  ⟨714, 192, 8, 10, 76⟩,
  ⟨714, 194, 8, 10, 88⟩,
  ⟨714, 200, 8, 10, 88⟩,
  ⟨714, 202, 8, 12, 84⟩,
  ⟨714, 512, 8, 10, 50⟩,
  ⟨714, 514, 8, 10, 76⟩,
  ⟨714, 520, 8, 10, 76⟩,
  ⟨714, 522, 8, 10, 86⟩,
  ⟨714, 576, 8, 10, 76⟩,
  ⟨714, 578, 8, 10, 88⟩,
  ⟨714, 584, 8, 10, 88⟩,
  ⟨714, 586, 8, 12, 84⟩,
  ⟨714, 640, 8, 10, 76⟩,
  ⟨714, 642, 8, 10, 88⟩,
  ⟨714, 648, 8, 10, 88⟩,
  ⟨714, 650, 8, 12, 84⟩,
  ⟨714, 704, 6, 12, 76⟩,
  ⟨714, 706, 4, 12, 74⟩,
  ⟨714, 712, 4, 12, 74⟩,
  ⟨714, 714, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L5StarRange713Keys : erdos1011PriceS10A6L5StarRange713Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange713Domain 713 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange713Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange713Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange713 {R J : Nat}
    (hR : 713 ≤ R ∧ R < 715) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange713Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange713Keys erdos1011PriceS10A6L5StarRange713Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange713
