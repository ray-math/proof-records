import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange622Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange622Table : List Erdos1011PriceWitness := [
  ⟨622, 2, 8, 6, 48⟩,
  ⟨622, 4, 8, 8, 48⟩,
  ⟨622, 8, 8, 6, 48⟩,
  ⟨622, 10, 6, 8, 80⟩,
  ⟨622, 32, 8, 8, 48⟩,
  ⟨622, 34, 6, 8, 80⟩,
  ⟨622, 36, 6, 8, 80⟩,
  ⟨622, 40, 6, 8, 80⟩,
  ⟨622, 42, 6, 8, 96⟩,
  ⟨622, 64, 8, 8, 48⟩,
  ⟨622, 66, 6, 8, 80⟩,
  ⟨622, 68, 6, 8, 80⟩,
  ⟨622, 72, 6, 8, 80⟩,
  ⟨622, 74, 6, 8, 96⟩,
  ⟨622, 96, 6, 8, 80⟩,
  ⟨622, 98, 6, 10, 96⟩,
  ⟨622, 100, 6, 10, 96⟩,
  ⟨622, 104, 6, 10, 96⟩,
  ⟨622, 106, 6, 10, 102⟩,
  ⟨622, 512, 8, 8, 48⟩,
  ⟨622, 514, 6, 8, 80⟩,
  ⟨622, 516, 6, 8, 80⟩,
  ⟨622, 520, 6, 8, 80⟩,
  ⟨622, 522, 6, 8, 96⟩,
  ⟨622, 544, 6, 8, 80⟩,
  ⟨622, 546, 6, 10, 96⟩,
  ⟨622, 548, 6, 10, 96⟩,
  ⟨622, 552, 6, 10, 96⟩,
  ⟨622, 554, 6, 10, 102⟩,
  ⟨622, 576, 6, 8, 80⟩,
  ⟨622, 578, 6, 10, 96⟩,
  ⟨622, 580, 6, 10, 96⟩,
  ⟨622, 584, 6, 10, 96⟩,
  ⟨622, 586, 6, 10, 102⟩,
  ⟨622, 608, 6, 10, 96⟩,
  ⟨622, 610, 6, 12, 102⟩,
  ⟨622, 612, 4, 12, 100⟩,
  ⟨622, 616, 6, 12, 102⟩,
  ⟨622, 618, 6, 12, 94⟩]

theorem erdos1011PriceS10A6L5StarRange622Keys : erdos1011PriceS10A6L5StarRange622Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange622Domain 622 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange622Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange622Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange622 {R J : Nat}
    (hR : 622 ≤ R ∧ R < 623) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange622Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange622Keys erdos1011PriceS10A6L5StarRange622Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange622
