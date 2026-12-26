import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange863J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 837))
def erdos1011PriceS10A6L5StarRange863J0Table : List Erdos1011PriceWitness := [
  ⟨863, 1, 4, 4, 48⟩,
  ⟨863, 2, 4, 4, 48⟩,
  ⟨863, 4, 4, 4, 48⟩,
  ⟨863, 5, 4, 6, 74⟩,
  ⟨863, 8, 4, 4, 48⟩,
  ⟨863, 9, 4, 6, 74⟩,
  ⟨863, 10, 4, 6, 74⟩,
  ⟨863, 16, 4, 4, 48⟩,
  ⟨863, 18, 4, 6, 74⟩,
  ⟨863, 20, 4, 6, 74⟩,
  ⟨863, 64, 4, 4, 48⟩,
  ⟨863, 65, 4, 6, 74⟩,
  ⟨863, 66, 4, 6, 74⟩,
  ⟨863, 68, 4, 6, 74⟩,
  ⟨863, 69, 4, 8, 96⟩,
  ⟨863, 72, 4, 6, 74⟩,
  ⟨863, 73, 4, 8, 96⟩,
  ⟨863, 74, 4, 8, 96⟩,
  ⟨863, 80, 4, 6, 74⟩,
  ⟨863, 82, 4, 8, 96⟩,
  ⟨863, 84, 4, 8, 96⟩,
  ⟨863, 256, 4, 4, 48⟩,
  ⟨863, 257, 4, 6, 74⟩,
  ⟨863, 258, 4, 6, 74⟩,
  ⟨863, 260, 4, 6, 74⟩,
  ⟨863, 261, 4, 8, 96⟩,
  ⟨863, 264, 4, 6, 74⟩,
  ⟨863, 265, 4, 8, 96⟩,
  ⟨863, 266, 4, 8, 96⟩,
  ⟨863, 272, 4, 6, 74⟩,
  ⟨863, 274, 4, 8, 96⟩,
  ⟨863, 276, 4, 8, 96⟩,
  ⟨863, 320, 4, 6, 74⟩,
  ⟨863, 321, 4, 8, 96⟩,
  ⟨863, 322, 4, 8, 96⟩,
  ⟨863, 324, 4, 8, 96⟩,
  ⟨863, 325, 4, 10, 114⟩,
  ⟨863, 328, 4, 8, 96⟩,
  ⟨863, 329, 4, 10, 114⟩,
  ⟨863, 330, 4, 10, 114⟩,
  ⟨863, 336, 4, 8, 96⟩,
  ⟨863, 338, 4, 10, 114⟩,
  ⟨863, 340, 4, 10, 114⟩,
  ⟨863, 512, 4, 4, 48⟩,
  ⟨863, 513, 4, 6, 74⟩,
  ⟨863, 514, 4, 6, 74⟩,
  ⟨863, 516, 4, 6, 74⟩,
  ⟨863, 517, 4, 8, 96⟩,
  ⟨863, 520, 4, 6, 74⟩,
  ⟨863, 521, 4, 8, 96⟩,
  ⟨863, 522, 4, 8, 96⟩,
  ⟨863, 528, 4, 6, 74⟩,
  ⟨863, 530, 4, 8, 96⟩,
  ⟨863, 532, 4, 8, 96⟩,
  ⟨863, 576, 4, 6, 74⟩,
  ⟨863, 577, 4, 8, 96⟩,
  ⟨863, 578, 4, 8, 96⟩,
  ⟨863, 580, 4, 8, 96⟩,
  ⟨863, 581, 4, 10, 114⟩,
  ⟨863, 584, 4, 8, 96⟩,
  ⟨863, 585, 4, 10, 114⟩,
  ⟨863, 586, 4, 10, 114⟩,
  ⟨863, 592, 4, 8, 96⟩,
  ⟨863, 594, 4, 10, 114⟩,
  ⟨863, 596, 4, 10, 114⟩,
  ⟨863, 768, 4, 6, 74⟩,
  ⟨863, 769, 4, 8, 96⟩,
  ⟨863, 770, 4, 8, 96⟩,
  ⟨863, 772, 4, 8, 96⟩,
  ⟨863, 773, 4, 10, 114⟩,
  ⟨863, 776, 4, 8, 96⟩,
  ⟨863, 777, 4, 10, 114⟩,
  ⟨863, 778, 4, 10, 114⟩,
  ⟨863, 784, 4, 8, 96⟩,
  ⟨863, 786, 4, 10, 114⟩,
  ⟨863, 788, 4, 10, 114⟩,
  ⟨863, 832, 4, 8, 96⟩,
  ⟨863, 833, 4, 10, 114⟩,
  ⟨863, 834, 4, 10, 114⟩,
  ⟨863, 836, 4, 10, 114⟩]

theorem erdos1011PriceS10A6L5StarRange863J0Keys : erdos1011PriceS10A6L5StarRange863J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange863J0Domain 863 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange863J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange863J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange863J0 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 864) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 837)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange863J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange863J0Keys erdos1011PriceS10A6L5StarRange863J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange863J0
