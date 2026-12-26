import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range875J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 840))
def erdos1011PriceS10A4L5Range875J0Table : List Erdos1011PriceWitness := [
  ⟨875, 1, 6, 4, 50⟩,
  ⟨875, 2, 6, 4, 50⟩,
  ⟨875, 8, 6, 2, 48⟩,
  ⟨875, 9, 6, 4, 80⟩,
  ⟨875, 10, 6, 4, 80⟩,
  ⟨875, 32, 6, 6, 50⟩,
  ⟨875, 33, 6, 6, 82⟩,
  ⟨875, 34, 6, 6, 82⟩,
  ⟨875, 40, 6, 6, 80⟩,
  ⟨875, 41, 6, 6, 102⟩,
  ⟨875, 42, 6, 6, 102⟩,
  ⟨875, 64, 6, 6, 50⟩,
  ⟨875, 65, 6, 6, 82⟩,
  ⟨875, 66, 6, 6, 82⟩,
  ⟨875, 72, 6, 6, 80⟩,
  ⟨875, 73, 6, 6, 102⟩,
  ⟨875, 74, 6, 6, 102⟩,
  ⟨875, 96, 4, 8, 80⟩,
  ⟨875, 97, 4, 8, 94⟩,
  ⟨875, 98, 4, 8, 94⟩,
  ⟨875, 104, 4, 8, 96⟩,
  ⟨875, 105, 4, 8, 102⟩,
  ⟨875, 106, 4, 8, 102⟩,
  ⟨875, 256, 6, 6, 50⟩,
  ⟨875, 257, 6, 6, 82⟩,
  ⟨875, 258, 6, 6, 82⟩,
  ⟨875, 264, 6, 6, 80⟩,
  ⟨875, 265, 6, 6, 102⟩,
  ⟨875, 266, 6, 6, 102⟩,
  ⟨875, 288, 4, 8, 80⟩,
  ⟨875, 289, 4, 8, 94⟩,
  ⟨875, 290, 4, 8, 94⟩,
  ⟨875, 296, 4, 8, 96⟩,
  ⟨875, 297, 4, 8, 102⟩,
  ⟨875, 298, 4, 8, 102⟩,
  ⟨875, 320, 4, 8, 80⟩,
  ⟨875, 321, 4, 8, 94⟩,
  ⟨875, 322, 4, 8, 94⟩,
  ⟨875, 328, 4, 8, 96⟩,
  ⟨875, 329, 4, 8, 102⟩,
  ⟨875, 330, 4, 8, 102⟩,
  ⟨875, 352, 4, 8, 86⟩,
  ⟨875, 353, 4, 8, 92⟩,
  ⟨875, 354, 4, 8, 92⟩,
  ⟨875, 360, 4, 8, 94⟩,
  ⟨875, 512, 6, 6, 50⟩,
  ⟨875, 513, 6, 6, 82⟩,
  ⟨875, 514, 6, 6, 82⟩,
  ⟨875, 520, 6, 6, 80⟩,
  ⟨875, 521, 6, 6, 102⟩,
  ⟨875, 522, 6, 6, 102⟩,
  ⟨875, 544, 4, 8, 80⟩,
  ⟨875, 545, 4, 8, 94⟩,
  ⟨875, 546, 4, 8, 94⟩,
  ⟨875, 552, 4, 8, 96⟩,
  ⟨875, 553, 4, 8, 102⟩,
  ⟨875, 554, 4, 8, 102⟩,
  ⟨875, 576, 4, 8, 80⟩,
  ⟨875, 577, 4, 8, 94⟩,
  ⟨875, 578, 4, 8, 94⟩,
  ⟨875, 584, 4, 8, 96⟩,
  ⟨875, 585, 4, 8, 102⟩,
  ⟨875, 586, 4, 8, 102⟩,
  ⟨875, 608, 4, 8, 86⟩,
  ⟨875, 609, 4, 8, 92⟩,
  ⟨875, 610, 4, 8, 92⟩,
  ⟨875, 616, 4, 8, 94⟩,
  ⟨875, 768, 4, 8, 80⟩,
  ⟨875, 769, 4, 8, 94⟩,
  ⟨875, 770, 4, 8, 94⟩,
  ⟨875, 776, 4, 8, 96⟩,
  ⟨875, 777, 4, 8, 102⟩,
  ⟨875, 778, 4, 8, 102⟩,
  ⟨875, 800, 4, 8, 86⟩,
  ⟨875, 801, 4, 8, 92⟩,
  ⟨875, 802, 4, 8, 92⟩,
  ⟨875, 808, 4, 8, 94⟩,
  ⟨875, 832, 4, 8, 86⟩,
  ⟨875, 833, 4, 8, 92⟩,
  ⟨875, 834, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range875J0Keys : erdos1011PriceS10A4L5Range875J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range875J0Domain 875 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range875J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range875J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range875J0 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 840)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range875J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range875J0Keys erdos1011PriceS10A4L5Range875J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range875J0
