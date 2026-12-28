import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange735J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 709))
def erdos1011PriceS10A6L5StarRange735J0Table : List Erdos1011PriceWitness := [
  ⟨735, 1, 4, 4, 48⟩,
  ⟨735, 2, 4, 4, 48⟩,
  ⟨735, 4, 4, 4, 48⟩,
  ⟨735, 5, 4, 6, 74⟩,
  ⟨735, 8, 4, 4, 48⟩,
  ⟨735, 9, 4, 6, 74⟩,
  ⟨735, 10, 4, 6, 74⟩,
  ⟨735, 16, 4, 4, 48⟩,
  ⟨735, 18, 4, 6, 74⟩,
  ⟨735, 20, 4, 6, 74⟩,
  ⟨735, 64, 4, 4, 48⟩,
  ⟨735, 65, 4, 6, 74⟩,
  ⟨735, 66, 4, 6, 74⟩,
  ⟨735, 68, 4, 6, 74⟩,
  ⟨735, 69, 4, 8, 96⟩,
  ⟨735, 72, 4, 6, 74⟩,
  ⟨735, 73, 4, 8, 96⟩,
  ⟨735, 74, 4, 8, 96⟩,
  ⟨735, 80, 4, 6, 74⟩,
  ⟨735, 82, 4, 8, 96⟩,
  ⟨735, 84, 4, 8, 96⟩,
  ⟨735, 128, 4, 4, 48⟩,
  ⟨735, 129, 4, 6, 74⟩,
  ⟨735, 130, 4, 6, 74⟩,
  ⟨735, 132, 4, 6, 74⟩,
  ⟨735, 133, 4, 8, 96⟩,
  ⟨735, 136, 4, 6, 74⟩,
  ⟨735, 137, 4, 8, 96⟩,
  ⟨735, 138, 4, 8, 96⟩,
  ⟨735, 144, 4, 6, 74⟩,
  ⟨735, 146, 4, 8, 96⟩,
  ⟨735, 148, 4, 8, 96⟩,
  ⟨735, 192, 4, 6, 74⟩,
  ⟨735, 193, 4, 8, 96⟩,
  ⟨735, 194, 4, 8, 96⟩,
  ⟨735, 196, 4, 8, 96⟩,
  ⟨735, 197, 4, 10, 114⟩,
  ⟨735, 200, 4, 8, 96⟩,
  ⟨735, 201, 4, 10, 114⟩,
  ⟨735, 202, 4, 10, 114⟩,
  ⟨735, 208, 4, 8, 96⟩,
  ⟨735, 210, 4, 10, 114⟩,
  ⟨735, 212, 4, 10, 114⟩,
  ⟨735, 512, 4, 4, 48⟩,
  ⟨735, 513, 4, 6, 74⟩,
  ⟨735, 514, 4, 6, 74⟩,
  ⟨735, 516, 4, 6, 74⟩,
  ⟨735, 517, 4, 8, 96⟩,
  ⟨735, 520, 4, 6, 74⟩,
  ⟨735, 521, 4, 8, 96⟩,
  ⟨735, 522, 4, 8, 96⟩,
  ⟨735, 528, 4, 6, 74⟩,
  ⟨735, 530, 4, 8, 96⟩,
  ⟨735, 532, 4, 8, 96⟩,
  ⟨735, 576, 4, 6, 74⟩,
  ⟨735, 577, 4, 8, 96⟩,
  ⟨735, 578, 4, 8, 96⟩,
  ⟨735, 580, 4, 8, 96⟩,
  ⟨735, 581, 4, 10, 114⟩,
  ⟨735, 584, 4, 8, 96⟩,
  ⟨735, 585, 4, 10, 114⟩,
  ⟨735, 586, 4, 10, 114⟩,
  ⟨735, 592, 4, 8, 96⟩,
  ⟨735, 594, 4, 10, 114⟩,
  ⟨735, 596, 4, 10, 114⟩,
  ⟨735, 640, 4, 6, 74⟩,
  ⟨735, 641, 4, 8, 96⟩,
  ⟨735, 642, 4, 8, 96⟩,
  ⟨735, 644, 4, 8, 96⟩,
  ⟨735, 645, 4, 10, 114⟩,
  ⟨735, 648, 4, 8, 96⟩,
  ⟨735, 649, 4, 10, 114⟩,
  ⟨735, 650, 4, 10, 114⟩,
  ⟨735, 656, 4, 8, 96⟩,
  ⟨735, 658, 4, 10, 114⟩,
  ⟨735, 660, 4, 10, 114⟩,
  ⟨735, 704, 4, 8, 96⟩,
  ⟨735, 705, 4, 10, 114⟩,
  ⟨735, 706, 4, 10, 114⟩,
  ⟨735, 708, 4, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange735J0Keys : erdos1011PriceS10A6L5StarRange735J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange735J0Domain 735 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange735J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange735J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange735J0 {R J : Nat}
    (hR : 735 ≤ R ∧ R < 736) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 709)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange735J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange735J0Keys erdos1011PriceS10A6L5StarRange735J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange735J0
