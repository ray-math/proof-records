import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range886J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A4L5Range886J0Table : List Erdos1011PriceWitness := [
  ⟨886, 2, 6, 4, 50⟩,
  ⟨886, 4, 6, 4, 50⟩,
  ⟨886, 16, 6, 2, 48⟩,
  ⟨886, 18, 6, 4, 80⟩,
  ⟨886, 20, 6, 4, 80⟩,
  ⟨886, 32, 6, 6, 50⟩,
  ⟨886, 34, 6, 6, 82⟩,
  ⟨886, 36, 6, 6, 82⟩,
  ⟨886, 48, 6, 6, 80⟩,
  ⟨886, 50, 6, 6, 102⟩,
  ⟨886, 52, 6, 6, 102⟩,
  ⟨886, 64, 6, 6, 50⟩,
  ⟨886, 66, 6, 6, 82⟩,
  ⟨886, 68, 6, 6, 82⟩,
  ⟨886, 80, 6, 6, 80⟩,
  ⟨886, 82, 6, 6, 102⟩,
  ⟨886, 84, 6, 6, 102⟩,
  ⟨886, 96, 4, 8, 80⟩,
  ⟨886, 98, 4, 8, 94⟩,
  ⟨886, 100, 4, 8, 94⟩,
  ⟨886, 112, 4, 8, 96⟩,
  ⟨886, 114, 4, 8, 102⟩,
  ⟨886, 116, 4, 8, 102⟩,
  ⟨886, 256, 6, 6, 50⟩,
  ⟨886, 258, 6, 6, 82⟩,
  ⟨886, 260, 6, 6, 82⟩,
  ⟨886, 272, 6, 6, 80⟩,
  ⟨886, 274, 6, 6, 102⟩,
  ⟨886, 276, 6, 6, 102⟩,
  ⟨886, 288, 4, 8, 80⟩,
  ⟨886, 290, 4, 8, 94⟩,
  ⟨886, 292, 4, 8, 94⟩,
  ⟨886, 304, 4, 8, 96⟩,
  ⟨886, 306, 4, 8, 102⟩,
  ⟨886, 308, 4, 8, 102⟩,
  ⟨886, 320, 4, 8, 80⟩,
  ⟨886, 322, 4, 8, 94⟩,
  ⟨886, 324, 4, 8, 94⟩,
  ⟨886, 336, 4, 8, 96⟩,
  ⟨886, 338, 4, 8, 102⟩,
  ⟨886, 340, 4, 8, 102⟩,
  ⟨886, 352, 4, 8, 86⟩,
  ⟨886, 354, 4, 8, 92⟩,
  ⟨886, 356, 4, 8, 92⟩,
  ⟨886, 368, 4, 8, 94⟩,
  ⟨886, 512, 6, 6, 50⟩,
  ⟨886, 514, 6, 6, 82⟩,
  ⟨886, 516, 6, 6, 82⟩,
  ⟨886, 528, 6, 6, 80⟩,
  ⟨886, 530, 6, 6, 102⟩,
  ⟨886, 532, 6, 6, 102⟩,
  ⟨886, 544, 4, 8, 80⟩,
  ⟨886, 546, 4, 8, 94⟩,
  ⟨886, 548, 4, 8, 94⟩,
  ⟨886, 560, 4, 8, 96⟩,
  ⟨886, 562, 4, 8, 102⟩,
  ⟨886, 564, 4, 8, 102⟩,
  ⟨886, 576, 4, 8, 80⟩,
  ⟨886, 578, 4, 8, 94⟩,
  ⟨886, 580, 4, 8, 94⟩,
  ⟨886, 592, 4, 8, 96⟩,
  ⟨886, 594, 4, 8, 102⟩,
  ⟨886, 596, 4, 8, 102⟩,
  ⟨886, 608, 4, 8, 86⟩,
  ⟨886, 610, 4, 8, 92⟩,
  ⟨886, 612, 4, 8, 92⟩,
  ⟨886, 624, 4, 8, 94⟩,
  ⟨886, 768, 4, 8, 80⟩,
  ⟨886, 770, 4, 8, 94⟩,
  ⟨886, 772, 4, 8, 94⟩,
  ⟨886, 784, 4, 8, 96⟩,
  ⟨886, 786, 4, 8, 102⟩,
  ⟨886, 788, 4, 8, 102⟩,
  ⟨886, 800, 4, 8, 86⟩,
  ⟨886, 802, 4, 8, 92⟩,
  ⟨886, 804, 4, 8, 92⟩,
  ⟨886, 816, 4, 8, 94⟩,
  ⟨886, 832, 4, 8, 86⟩,
  ⟨886, 834, 4, 8, 92⟩,
  ⟨886, 836, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range886J0Keys : erdos1011PriceS10A4L5Range886J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range886J0Domain 886 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range886J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range886J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range886J0 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 887) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range886J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range886J0Keys erdos1011PriceS10A4L5Range886J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range886J0
