import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange831J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 805))
def erdos1011PriceS10A7L5EdgeRange831J0Table : List Erdos1011PriceWitness := [
  ⟨831, 1, 4, 4, 48⟩,
  ⟨831, 2, 4, 4, 48⟩,
  ⟨831, 4, 4, 4, 48⟩,
  ⟨831, 5, 4, 6, 74⟩,
  ⟨831, 8, 4, 4, 48⟩,
  ⟨831, 9, 4, 6, 74⟩,
  ⟨831, 10, 4, 6, 74⟩,
  ⟨831, 16, 4, 4, 48⟩,
  ⟨831, 18, 4, 6, 74⟩,
  ⟨831, 20, 4, 6, 74⟩,
  ⟨831, 32, 4, 4, 48⟩,
  ⟨831, 33, 4, 6, 74⟩,
  ⟨831, 34, 4, 6, 74⟩,
  ⟨831, 36, 4, 6, 74⟩,
  ⟨831, 37, 4, 8, 96⟩,
  ⟨831, 40, 4, 6, 74⟩,
  ⟨831, 41, 4, 8, 96⟩,
  ⟨831, 42, 4, 8, 96⟩,
  ⟨831, 48, 4, 6, 74⟩,
  ⟨831, 50, 4, 8, 96⟩,
  ⟨831, 52, 4, 8, 96⟩,
  ⟨831, 256, 4, 4, 48⟩,
  ⟨831, 257, 4, 6, 74⟩,
  ⟨831, 258, 4, 6, 74⟩,
  ⟨831, 260, 4, 6, 74⟩,
  ⟨831, 261, 4, 8, 96⟩,
  ⟨831, 264, 4, 6, 74⟩,
  ⟨831, 265, 4, 8, 96⟩,
  ⟨831, 266, 4, 8, 96⟩,
  ⟨831, 272, 4, 6, 74⟩,
  ⟨831, 274, 4, 8, 96⟩,
  ⟨831, 276, 4, 8, 96⟩,
  ⟨831, 288, 4, 6, 74⟩,
  ⟨831, 289, 4, 8, 96⟩,
  ⟨831, 290, 4, 8, 96⟩,
  ⟨831, 292, 4, 8, 96⟩,
  ⟨831, 293, 4, 10, 114⟩,
  ⟨831, 296, 4, 8, 96⟩,
  ⟨831, 297, 4, 10, 114⟩,
  ⟨831, 298, 4, 10, 114⟩,
  ⟨831, 304, 4, 8, 96⟩,
  ⟨831, 306, 4, 10, 114⟩,
  ⟨831, 308, 4, 10, 114⟩,
  ⟨831, 512, 4, 4, 48⟩,
  ⟨831, 513, 4, 6, 74⟩,
  ⟨831, 514, 4, 6, 74⟩,
  ⟨831, 516, 4, 6, 74⟩,
  ⟨831, 517, 4, 8, 96⟩,
  ⟨831, 520, 4, 6, 74⟩,
  ⟨831, 521, 4, 8, 96⟩,
  ⟨831, 522, 4, 8, 96⟩,
  ⟨831, 528, 4, 6, 74⟩,
  ⟨831, 530, 4, 8, 96⟩,
  ⟨831, 532, 4, 8, 96⟩,
  ⟨831, 544, 4, 6, 74⟩,
  ⟨831, 545, 4, 8, 96⟩,
  ⟨831, 546, 4, 8, 96⟩,
  ⟨831, 548, 4, 8, 96⟩,
  ⟨831, 549, 4, 10, 114⟩,
  ⟨831, 552, 4, 8, 96⟩,
  ⟨831, 553, 4, 10, 114⟩,
  ⟨831, 554, 4, 10, 114⟩,
  ⟨831, 560, 4, 8, 96⟩,
  ⟨831, 562, 4, 10, 114⟩,
  ⟨831, 564, 4, 10, 114⟩,
  ⟨831, 768, 4, 6, 74⟩,
  ⟨831, 769, 4, 8, 96⟩,
  ⟨831, 770, 4, 8, 96⟩,
  ⟨831, 772, 4, 8, 96⟩,
  ⟨831, 773, 4, 10, 114⟩,
  ⟨831, 776, 4, 8, 96⟩,
  ⟨831, 777, 4, 10, 114⟩,
  ⟨831, 778, 4, 10, 114⟩,
  ⟨831, 784, 4, 8, 96⟩,
  ⟨831, 786, 4, 10, 114⟩,
  ⟨831, 788, 4, 10, 114⟩,
  ⟨831, 800, 4, 8, 96⟩,
  ⟨831, 801, 4, 10, 114⟩,
  ⟨831, 802, 4, 10, 114⟩,
  ⟨831, 804, 4, 10, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange831J0Keys : erdos1011PriceS10A7L5EdgeRange831J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange831J0Domain 831 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange831J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange831J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange831J0 {R J : Nat}
    (hR : 831 ≤ R ∧ R < 832) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 805)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange831J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange831J0Keys erdos1011PriceS10A7L5EdgeRange831J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange831J0
