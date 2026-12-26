import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange703J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 677))
def erdos1011PriceS10A6L5StarRange703J0Table : List Erdos1011PriceWitness := [
  ⟨703, 1, 4, 4, 48⟩,
  ⟨703, 2, 4, 4, 48⟩,
  ⟨703, 4, 4, 4, 48⟩,
  ⟨703, 5, 4, 6, 74⟩,
  ⟨703, 8, 4, 4, 48⟩,
  ⟨703, 9, 4, 6, 74⟩,
  ⟨703, 10, 4, 6, 74⟩,
  ⟨703, 16, 4, 4, 48⟩,
  ⟨703, 18, 4, 6, 74⟩,
  ⟨703, 20, 4, 6, 74⟩,
  ⟨703, 32, 4, 4, 48⟩,
  ⟨703, 33, 4, 6, 74⟩,
  ⟨703, 34, 4, 6, 74⟩,
  ⟨703, 36, 4, 6, 74⟩,
  ⟨703, 37, 4, 8, 96⟩,
  ⟨703, 40, 4, 6, 74⟩,
  ⟨703, 41, 4, 8, 96⟩,
  ⟨703, 42, 4, 8, 96⟩,
  ⟨703, 48, 4, 6, 74⟩,
  ⟨703, 50, 4, 8, 96⟩,
  ⟨703, 52, 4, 8, 96⟩,
  ⟨703, 128, 4, 4, 48⟩,
  ⟨703, 129, 4, 6, 74⟩,
  ⟨703, 130, 4, 6, 74⟩,
  ⟨703, 132, 4, 6, 74⟩,
  ⟨703, 133, 4, 8, 96⟩,
  ⟨703, 136, 4, 6, 74⟩,
  ⟨703, 137, 4, 8, 96⟩,
  ⟨703, 138, 4, 8, 96⟩,
  ⟨703, 144, 4, 6, 74⟩,
  ⟨703, 146, 4, 8, 96⟩,
  ⟨703, 148, 4, 8, 96⟩,
  ⟨703, 160, 4, 6, 74⟩,
  ⟨703, 161, 4, 8, 96⟩,
  ⟨703, 162, 4, 8, 96⟩,
  ⟨703, 164, 4, 8, 96⟩,
  ⟨703, 165, 4, 10, 114⟩,
  ⟨703, 168, 4, 8, 96⟩,
  ⟨703, 169, 4, 10, 114⟩,
  ⟨703, 170, 4, 10, 114⟩,
  ⟨703, 176, 4, 8, 96⟩,
  ⟨703, 178, 4, 10, 114⟩,
  ⟨703, 180, 4, 10, 114⟩,
  ⟨703, 512, 4, 4, 48⟩,
  ⟨703, 513, 4, 6, 74⟩,
  ⟨703, 514, 4, 6, 74⟩,
  ⟨703, 516, 4, 6, 74⟩,
  ⟨703, 517, 4, 8, 96⟩,
  ⟨703, 520, 4, 6, 74⟩,
  ⟨703, 521, 4, 8, 96⟩,
  ⟨703, 522, 4, 8, 96⟩,
  ⟨703, 528, 4, 6, 74⟩,
  ⟨703, 530, 4, 8, 96⟩,
  ⟨703, 532, 4, 8, 96⟩,
  ⟨703, 544, 4, 6, 74⟩,
  ⟨703, 545, 4, 8, 96⟩,
  ⟨703, 546, 4, 8, 96⟩,
  ⟨703, 548, 4, 8, 96⟩,
  ⟨703, 549, 4, 10, 114⟩,
  ⟨703, 552, 4, 8, 96⟩,
  ⟨703, 553, 4, 10, 114⟩,
  ⟨703, 554, 4, 10, 114⟩,
  ⟨703, 560, 4, 8, 96⟩,
  ⟨703, 562, 4, 10, 114⟩,
  ⟨703, 564, 4, 10, 114⟩,
  ⟨703, 640, 4, 6, 74⟩,
  ⟨703, 641, 4, 8, 96⟩,
  ⟨703, 642, 4, 8, 96⟩,
  ⟨703, 644, 4, 8, 96⟩,
  ⟨703, 645, 4, 10, 114⟩,
  ⟨703, 648, 4, 8, 96⟩,
  ⟨703, 649, 4, 10, 114⟩,
  ⟨703, 650, 4, 10, 114⟩,
  ⟨703, 656, 4, 8, 96⟩,
  ⟨703, 658, 4, 10, 114⟩,
  ⟨703, 660, 4, 10, 114⟩,
  ⟨703, 672, 4, 8, 96⟩,
  ⟨703, 673, 4, 10, 114⟩,
  ⟨703, 674, 4, 10, 114⟩,
  ⟨703, 676, 4, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange703J0Keys : erdos1011PriceS10A6L5StarRange703J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange703J0Domain 703 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange703J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange703J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange703J0 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 677)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange703J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange703J0Keys erdos1011PriceS10A6L5StarRange703J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange703J0
