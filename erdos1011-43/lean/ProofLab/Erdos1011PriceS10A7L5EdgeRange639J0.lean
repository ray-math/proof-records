import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange639J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 613))
def erdos1011PriceS10A7L5EdgeRange639J0Table : List Erdos1011PriceWitness := [
  ⟨639, 1, 4, 4, 48⟩,
  ⟨639, 2, 4, 4, 48⟩,
  ⟨639, 4, 4, 4, 48⟩,
  ⟨639, 5, 4, 6, 74⟩,
  ⟨639, 8, 4, 4, 48⟩,
  ⟨639, 9, 4, 6, 74⟩,
  ⟨639, 10, 4, 6, 74⟩,
  ⟨639, 16, 4, 4, 48⟩,
  ⟨639, 18, 4, 6, 74⟩,
  ⟨639, 20, 4, 6, 74⟩,
  ⟨639, 32, 4, 4, 48⟩,
  ⟨639, 33, 4, 6, 74⟩,
  ⟨639, 34, 4, 6, 74⟩,
  ⟨639, 36, 4, 6, 74⟩,
  ⟨639, 37, 4, 8, 96⟩,
  ⟨639, 40, 4, 6, 74⟩,
  ⟨639, 41, 4, 8, 96⟩,
  ⟨639, 42, 4, 8, 96⟩,
  ⟨639, 48, 4, 6, 74⟩,
  ⟨639, 50, 4, 8, 96⟩,
  ⟨639, 52, 4, 8, 96⟩,
  ⟨639, 64, 4, 4, 48⟩,
  ⟨639, 65, 4, 6, 74⟩,
  ⟨639, 66, 4, 6, 74⟩,
  ⟨639, 68, 4, 6, 74⟩,
  ⟨639, 69, 4, 8, 96⟩,
  ⟨639, 72, 4, 6, 74⟩,
  ⟨639, 73, 4, 8, 96⟩,
  ⟨639, 74, 4, 8, 96⟩,
  ⟨639, 80, 4, 6, 74⟩,
  ⟨639, 82, 4, 8, 96⟩,
  ⟨639, 84, 4, 8, 96⟩,
  ⟨639, 96, 4, 6, 74⟩,
  ⟨639, 97, 4, 8, 96⟩,
  ⟨639, 98, 4, 8, 96⟩,
  ⟨639, 100, 4, 8, 96⟩,
  ⟨639, 101, 4, 10, 114⟩,
  ⟨639, 104, 4, 8, 96⟩,
  ⟨639, 105, 4, 10, 114⟩,
  ⟨639, 106, 4, 10, 114⟩,
  ⟨639, 112, 4, 8, 96⟩,
  ⟨639, 114, 4, 10, 114⟩,
  ⟨639, 116, 4, 10, 114⟩,
  ⟨639, 512, 4, 4, 48⟩,
  ⟨639, 513, 4, 6, 74⟩,
  ⟨639, 514, 4, 6, 74⟩,
  ⟨639, 516, 4, 6, 74⟩,
  ⟨639, 517, 4, 8, 96⟩,
  ⟨639, 520, 4, 6, 74⟩,
  ⟨639, 521, 4, 8, 96⟩,
  ⟨639, 522, 4, 8, 96⟩,
  ⟨639, 528, 4, 6, 74⟩,
  ⟨639, 530, 4, 8, 96⟩,
  ⟨639, 532, 4, 8, 96⟩,
  ⟨639, 544, 4, 6, 74⟩,
  ⟨639, 545, 4, 8, 96⟩,
  ⟨639, 546, 4, 8, 96⟩,
  ⟨639, 548, 4, 8, 96⟩,
  ⟨639, 549, 4, 10, 114⟩,
  ⟨639, 552, 4, 8, 96⟩,
  ⟨639, 553, 4, 10, 114⟩,
  ⟨639, 554, 4, 10, 114⟩,
  ⟨639, 560, 4, 8, 96⟩,
  ⟨639, 562, 4, 10, 114⟩,
  ⟨639, 564, 4, 10, 114⟩,
  ⟨639, 576, 4, 6, 74⟩,
  ⟨639, 577, 4, 8, 96⟩,
  ⟨639, 578, 4, 8, 96⟩,
  ⟨639, 580, 4, 8, 96⟩,
  ⟨639, 581, 4, 10, 114⟩,
  ⟨639, 584, 4, 8, 96⟩,
  ⟨639, 585, 4, 10, 114⟩,
  ⟨639, 586, 4, 10, 114⟩,
  ⟨639, 592, 4, 8, 96⟩,
  ⟨639, 594, 4, 10, 114⟩,
  ⟨639, 596, 4, 10, 114⟩,
  ⟨639, 608, 4, 8, 96⟩,
  ⟨639, 609, 4, 10, 114⟩,
  ⟨639, 610, 4, 10, 114⟩,
  ⟨639, 612, 4, 10, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange639J0Keys : erdos1011PriceS10A7L5EdgeRange639J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange639J0Domain 639 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange639J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange639J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange639J0 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 640) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 613)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange639J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange639J0Keys erdos1011PriceS10A7L5EdgeRange639J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange639J0
