import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange814Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange814Table : List Erdos1011PriceWitness := [
  ⟨814, 2, 8, 6, 48⟩,
  ⟨814, 4, 8, 8, 48⟩,
  ⟨814, 8, 8, 6, 48⟩,
  ⟨814, 10, 6, 8, 80⟩,
  ⟨814, 32, 8, 8, 48⟩,
  ⟨814, 34, 6, 8, 80⟩,
  ⟨814, 36, 6, 8, 80⟩,
  ⟨814, 40, 6, 8, 80⟩,
  ⟨814, 42, 6, 8, 96⟩,
  ⟨814, 256, 8, 8, 48⟩,
  ⟨814, 258, 6, 8, 80⟩,
  ⟨814, 260, 6, 8, 80⟩,
  ⟨814, 264, 6, 8, 80⟩,
  ⟨814, 266, 6, 8, 96⟩,
  ⟨814, 288, 6, 8, 80⟩,
  ⟨814, 290, 6, 10, 96⟩,
  ⟨814, 292, 6, 10, 96⟩,
  ⟨814, 296, 6, 10, 96⟩,
  ⟨814, 298, 6, 10, 102⟩,
  ⟨814, 512, 8, 8, 48⟩,
  ⟨814, 514, 6, 8, 80⟩,
  ⟨814, 516, 6, 8, 80⟩,
  ⟨814, 520, 6, 8, 80⟩,
  ⟨814, 522, 6, 8, 96⟩,
  ⟨814, 544, 6, 8, 80⟩,
  ⟨814, 546, 6, 10, 96⟩,
  ⟨814, 548, 6, 10, 96⟩,
  ⟨814, 552, 6, 10, 96⟩,
  ⟨814, 554, 6, 10, 102⟩,
  ⟨814, 768, 6, 8, 80⟩,
  ⟨814, 770, 6, 10, 96⟩,
  ⟨814, 772, 6, 10, 96⟩,
  ⟨814, 776, 6, 10, 96⟩,
  ⟨814, 778, 6, 10, 102⟩,
  ⟨814, 800, 6, 10, 96⟩,
  ⟨814, 802, 6, 12, 102⟩,
  ⟨814, 804, 4, 12, 100⟩,
  ⟨814, 808, 6, 12, 102⟩,
  ⟨814, 810, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange814Keys : erdos1011PriceS10A6L5StarRange814Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange814Domain 814 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange814Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange814Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange814 {R J : Nat}
    (hR : 814 ≤ R ∧ R < 815) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange814Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange814Keys erdos1011PriceS10A6L5StarRange814Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange814
