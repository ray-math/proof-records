import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange636Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange636Table : List Erdos1011PriceWitness := [
  ⟨636, 4, 8, 6, 48⟩,
  ⟨636, 8, 8, 8, 48⟩,
  ⟨636, 16, 8, 6, 48⟩,
  ⟨636, 20, 6, 8, 80⟩,
  ⟨636, 32, 8, 8, 48⟩,
  ⟨636, 36, 6, 8, 80⟩,
  ⟨636, 40, 6, 8, 80⟩,
  ⟨636, 48, 6, 8, 80⟩,
  ⟨636, 52, 6, 8, 96⟩,
  ⟨636, 64, 8, 8, 48⟩,
  ⟨636, 68, 6, 8, 80⟩,
  ⟨636, 72, 6, 8, 80⟩,
  ⟨636, 80, 6, 8, 80⟩,
  ⟨636, 84, 6, 8, 96⟩,
  ⟨636, 96, 6, 8, 80⟩,
  ⟨636, 100, 6, 10, 96⟩,
  ⟨636, 104, 6, 10, 96⟩,
  ⟨636, 112, 6, 10, 96⟩,
  ⟨636, 116, 6, 10, 102⟩,
  ⟨636, 512, 8, 8, 48⟩,
  ⟨636, 516, 6, 8, 80⟩,
  ⟨636, 520, 6, 8, 80⟩,
  ⟨636, 528, 6, 8, 80⟩,
  ⟨636, 532, 6, 8, 96⟩,
  ⟨636, 544, 6, 8, 80⟩,
  ⟨636, 548, 6, 10, 96⟩,
  ⟨636, 552, 6, 10, 96⟩,
  ⟨636, 560, 6, 10, 96⟩,
  ⟨636, 564, 6, 10, 102⟩,
  ⟨636, 576, 6, 8, 80⟩,
  ⟨636, 580, 6, 10, 96⟩,
  ⟨636, 584, 6, 10, 96⟩,
  ⟨636, 592, 6, 10, 96⟩,
  ⟨636, 596, 6, 10, 102⟩,
  ⟨636, 608, 6, 10, 96⟩,
  ⟨636, 612, 6, 12, 102⟩,
  ⟨636, 616, 4, 12, 100⟩,
  ⟨636, 624, 6, 12, 102⟩,
  ⟨636, 628, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange636Keys : erdos1011PriceS10A6L5StarRange636Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange636Domain 636 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange636Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange636Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange636 {R J : Nat}
    (hR : 636 ≤ R ∧ R < 637) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange636Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange636Keys erdos1011PriceS10A6L5StarRange636Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange636
