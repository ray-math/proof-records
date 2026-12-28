import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range890J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A4L5Range890J0Table : List Erdos1011PriceWitness := [
  ⟨890, 2, 6, 2, 48⟩,
  ⟨890, 8, 6, 4, 50⟩,
  ⟨890, 10, 6, 4, 80⟩,
  ⟨890, 16, 6, 4, 50⟩,
  ⟨890, 18, 6, 4, 80⟩,
  ⟨890, 32, 6, 6, 50⟩,
  ⟨890, 34, 6, 6, 80⟩,
  ⟨890, 40, 6, 6, 82⟩,
  ⟨890, 42, 6, 6, 102⟩,
  ⟨890, 48, 6, 6, 82⟩,
  ⟨890, 50, 6, 6, 102⟩,
  ⟨890, 64, 6, 6, 50⟩,
  ⟨890, 66, 6, 6, 80⟩,
  ⟨890, 72, 6, 6, 82⟩,
  ⟨890, 74, 6, 6, 102⟩,
  ⟨890, 80, 6, 6, 82⟩,
  ⟨890, 82, 6, 6, 102⟩,
  ⟨890, 96, 4, 8, 80⟩,
  ⟨890, 98, 4, 8, 96⟩,
  ⟨890, 104, 4, 8, 94⟩,
  ⟨890, 106, 4, 8, 102⟩,
  ⟨890, 112, 4, 8, 94⟩,
  ⟨890, 114, 4, 8, 102⟩,
  ⟨890, 256, 6, 6, 50⟩,
  ⟨890, 258, 6, 6, 80⟩,
  ⟨890, 264, 6, 6, 82⟩,
  ⟨890, 266, 6, 6, 102⟩,
  ⟨890, 272, 6, 6, 82⟩,
  ⟨890, 274, 6, 6, 102⟩,
  ⟨890, 288, 4, 8, 80⟩,
  ⟨890, 290, 4, 8, 96⟩,
  ⟨890, 296, 4, 8, 94⟩,
  ⟨890, 298, 4, 8, 102⟩,
  ⟨890, 304, 4, 8, 94⟩,
  ⟨890, 306, 4, 8, 102⟩,
  ⟨890, 320, 4, 8, 80⟩,
  ⟨890, 322, 4, 8, 96⟩,
  ⟨890, 328, 4, 8, 94⟩,
  ⟨890, 330, 4, 8, 102⟩,
  ⟨890, 336, 4, 8, 94⟩,
  ⟨890, 338, 4, 8, 102⟩,
  ⟨890, 352, 4, 8, 86⟩,
  ⟨890, 354, 4, 8, 94⟩,
  ⟨890, 360, 4, 8, 92⟩,
  ⟨890, 368, 4, 8, 92⟩,
  ⟨890, 512, 6, 6, 50⟩,
  ⟨890, 514, 6, 6, 80⟩,
  ⟨890, 520, 6, 6, 82⟩,
  ⟨890, 522, 6, 6, 102⟩,
  ⟨890, 528, 6, 6, 82⟩,
  ⟨890, 530, 6, 6, 102⟩,
  ⟨890, 544, 4, 8, 80⟩,
  ⟨890, 546, 4, 8, 96⟩,
  ⟨890, 552, 4, 8, 94⟩,
  ⟨890, 554, 4, 8, 102⟩,
  ⟨890, 560, 4, 8, 94⟩,
  ⟨890, 562, 4, 8, 102⟩,
  ⟨890, 576, 4, 8, 80⟩,
  ⟨890, 578, 4, 8, 96⟩,
  ⟨890, 584, 4, 8, 94⟩,
  ⟨890, 586, 4, 8, 102⟩,
  ⟨890, 592, 4, 8, 94⟩,
  ⟨890, 594, 4, 8, 102⟩,
  ⟨890, 608, 4, 8, 86⟩,
  ⟨890, 610, 4, 8, 94⟩,
  ⟨890, 616, 4, 8, 92⟩,
  ⟨890, 624, 4, 8, 92⟩,
  ⟨890, 768, 4, 8, 80⟩,
  ⟨890, 770, 4, 8, 96⟩,
  ⟨890, 776, 4, 8, 94⟩,
  ⟨890, 778, 4, 8, 102⟩,
  ⟨890, 784, 4, 8, 94⟩,
  ⟨890, 786, 4, 8, 102⟩,
  ⟨890, 800, 4, 8, 86⟩,
  ⟨890, 802, 4, 8, 94⟩,
  ⟨890, 808, 4, 8, 92⟩,
  ⟨890, 816, 4, 8, 92⟩,
  ⟨890, 832, 4, 8, 86⟩,
  ⟨890, 834, 4, 8, 94⟩,
  ⟨890, 840, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range890J0Keys : erdos1011PriceS10A4L5Range890J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range890J0Domain 890 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range890J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range890J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range890J0 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 891) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range890J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range890J0Keys erdos1011PriceS10A4L5Range890J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range890J0
