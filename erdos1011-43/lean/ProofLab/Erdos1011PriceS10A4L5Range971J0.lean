import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range971J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 904))
def erdos1011PriceS10A4L5Range971J0Table : List Erdos1011PriceWitness := [
  ⟨971, 1, 6, 4, 50⟩,
  ⟨971, 2, 6, 4, 50⟩,
  ⟨971, 8, 6, 2, 48⟩,
  ⟨971, 9, 6, 4, 80⟩,
  ⟨971, 10, 6, 4, 80⟩,
  ⟨971, 64, 6, 6, 50⟩,
  ⟨971, 65, 6, 6, 82⟩,
  ⟨971, 66, 6, 6, 82⟩,
  ⟨971, 72, 6, 6, 80⟩,
  ⟨971, 73, 6, 6, 102⟩,
  ⟨971, 74, 6, 6, 102⟩,
  ⟨971, 128, 6, 6, 50⟩,
  ⟨971, 129, 6, 6, 82⟩,
  ⟨971, 130, 6, 6, 82⟩,
  ⟨971, 136, 6, 6, 80⟩,
  ⟨971, 137, 6, 6, 102⟩,
  ⟨971, 138, 6, 6, 102⟩,
  ⟨971, 192, 4, 8, 80⟩,
  ⟨971, 193, 4, 8, 94⟩,
  ⟨971, 194, 4, 8, 94⟩,
  ⟨971, 200, 4, 8, 96⟩,
  ⟨971, 201, 4, 8, 102⟩,
  ⟨971, 202, 4, 8, 102⟩,
  ⟨971, 256, 6, 6, 50⟩,
  ⟨971, 257, 6, 6, 82⟩,
  ⟨971, 258, 6, 6, 82⟩,
  ⟨971, 264, 6, 6, 80⟩,
  ⟨971, 265, 6, 6, 102⟩,
  ⟨971, 266, 6, 6, 102⟩,
  ⟨971, 320, 4, 8, 80⟩,
  ⟨971, 321, 4, 8, 94⟩,
  ⟨971, 322, 4, 8, 94⟩,
  ⟨971, 328, 4, 8, 96⟩,
  ⟨971, 329, 4, 8, 102⟩,
  ⟨971, 330, 4, 8, 102⟩,
  ⟨971, 384, 4, 8, 80⟩,
  ⟨971, 385, 4, 8, 94⟩,
  ⟨971, 386, 4, 8, 94⟩,
  ⟨971, 392, 4, 8, 96⟩,
  ⟨971, 393, 4, 8, 102⟩,
  ⟨971, 394, 4, 8, 102⟩,
  ⟨971, 448, 4, 8, 86⟩,
  ⟨971, 449, 4, 8, 92⟩,
  ⟨971, 450, 4, 8, 92⟩,
  ⟨971, 456, 4, 8, 94⟩,
  ⟨971, 512, 6, 6, 50⟩,
  ⟨971, 513, 6, 6, 82⟩,
  ⟨971, 514, 6, 6, 82⟩,
  ⟨971, 520, 6, 6, 80⟩,
  ⟨971, 521, 6, 6, 102⟩,
  ⟨971, 522, 6, 6, 102⟩,
  ⟨971, 576, 4, 8, 80⟩,
  ⟨971, 577, 4, 8, 94⟩,
  ⟨971, 578, 4, 8, 94⟩,
  ⟨971, 584, 4, 8, 96⟩,
  ⟨971, 585, 4, 8, 102⟩,
  ⟨971, 586, 4, 8, 102⟩,
  ⟨971, 640, 4, 8, 80⟩,
  ⟨971, 641, 4, 8, 94⟩,
  ⟨971, 642, 4, 8, 94⟩,
  ⟨971, 648, 4, 8, 96⟩,
  ⟨971, 649, 4, 8, 102⟩,
  ⟨971, 650, 4, 8, 102⟩,
  ⟨971, 704, 4, 8, 86⟩,
  ⟨971, 705, 4, 8, 92⟩,
  ⟨971, 706, 4, 8, 92⟩,
  ⟨971, 712, 4, 8, 94⟩,
  ⟨971, 768, 4, 8, 80⟩,
  ⟨971, 769, 4, 8, 94⟩,
  ⟨971, 770, 4, 8, 94⟩,
  ⟨971, 776, 4, 8, 96⟩,
  ⟨971, 777, 4, 8, 102⟩,
  ⟨971, 778, 4, 8, 102⟩,
  ⟨971, 832, 4, 8, 86⟩,
  ⟨971, 833, 4, 8, 92⟩,
  ⟨971, 834, 4, 8, 92⟩,
  ⟨971, 840, 4, 8, 94⟩,
  ⟨971, 896, 4, 8, 86⟩,
  ⟨971, 897, 4, 8, 92⟩,
  ⟨971, 898, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range971J0Keys : erdos1011PriceS10A4L5Range971J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range971J0Domain 971 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range971J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range971J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range971J0 {R J : Nat}
    (hR : 971 ≤ R ∧ R < 972) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 904)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range971J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range971J0Keys erdos1011PriceS10A4L5Range971J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range971J0
