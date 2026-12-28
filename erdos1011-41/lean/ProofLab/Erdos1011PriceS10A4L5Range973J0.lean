import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range973J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 904))
def erdos1011PriceS10A4L5Range973J0Table : List Erdos1011PriceWitness := [
  ⟨973, 1, 6, 2, 48⟩,
  ⟨973, 4, 6, 4, 50⟩,
  ⟨973, 5, 6, 4, 80⟩,
  ⟨973, 8, 6, 4, 50⟩,
  ⟨973, 9, 6, 4, 80⟩,
  ⟨973, 64, 6, 6, 50⟩,
  ⟨973, 65, 6, 6, 80⟩,
  ⟨973, 68, 6, 6, 82⟩,
  ⟨973, 69, 6, 6, 102⟩,
  ⟨973, 72, 6, 6, 82⟩,
  ⟨973, 73, 6, 6, 102⟩,
  ⟨973, 128, 6, 6, 50⟩,
  ⟨973, 129, 6, 6, 80⟩,
  ⟨973, 132, 6, 6, 82⟩,
  ⟨973, 133, 6, 6, 102⟩,
  ⟨973, 136, 6, 6, 82⟩,
  ⟨973, 137, 6, 6, 102⟩,
  ⟨973, 192, 4, 8, 80⟩,
  ⟨973, 193, 4, 8, 96⟩,
  ⟨973, 196, 4, 8, 94⟩,
  ⟨973, 197, 4, 8, 102⟩,
  ⟨973, 200, 4, 8, 94⟩,
  ⟨973, 201, 4, 8, 102⟩,
  ⟨973, 256, 6, 6, 50⟩,
  ⟨973, 257, 6, 6, 80⟩,
  ⟨973, 260, 6, 6, 82⟩,
  ⟨973, 261, 6, 6, 102⟩,
  ⟨973, 264, 6, 6, 82⟩,
  ⟨973, 265, 6, 6, 102⟩,
  ⟨973, 320, 4, 8, 80⟩,
  ⟨973, 321, 4, 8, 96⟩,
  ⟨973, 324, 4, 8, 94⟩,
  ⟨973, 325, 4, 8, 102⟩,
  ⟨973, 328, 4, 8, 94⟩,
  ⟨973, 329, 4, 8, 102⟩,
  ⟨973, 384, 4, 8, 80⟩,
  ⟨973, 385, 4, 8, 96⟩,
  ⟨973, 388, 4, 8, 94⟩,
  ⟨973, 389, 4, 8, 102⟩,
  ⟨973, 392, 4, 8, 94⟩,
  ⟨973, 393, 4, 8, 102⟩,
  ⟨973, 448, 4, 8, 86⟩,
  ⟨973, 449, 4, 8, 94⟩,
  ⟨973, 452, 4, 8, 92⟩,
  ⟨973, 456, 4, 8, 92⟩,
  ⟨973, 512, 6, 6, 50⟩,
  ⟨973, 513, 6, 6, 80⟩,
  ⟨973, 516, 6, 6, 82⟩,
  ⟨973, 517, 6, 6, 102⟩,
  ⟨973, 520, 6, 6, 82⟩,
  ⟨973, 521, 6, 6, 102⟩,
  ⟨973, 576, 4, 8, 80⟩,
  ⟨973, 577, 4, 8, 96⟩,
  ⟨973, 580, 4, 8, 94⟩,
  ⟨973, 581, 4, 8, 102⟩,
  ⟨973, 584, 4, 8, 94⟩,
  ⟨973, 585, 4, 8, 102⟩,
  ⟨973, 640, 4, 8, 80⟩,
  ⟨973, 641, 4, 8, 96⟩,
  ⟨973, 644, 4, 8, 94⟩,
  ⟨973, 645, 4, 8, 102⟩,
  ⟨973, 648, 4, 8, 94⟩,
  ⟨973, 649, 4, 8, 102⟩,
  ⟨973, 704, 4, 8, 86⟩,
  ⟨973, 705, 4, 8, 94⟩,
  ⟨973, 708, 4, 8, 92⟩,
  ⟨973, 712, 4, 8, 92⟩,
  ⟨973, 768, 4, 8, 80⟩,
  ⟨973, 769, 4, 8, 96⟩,
  ⟨973, 772, 4, 8, 94⟩,
  ⟨973, 773, 4, 8, 102⟩,
  ⟨973, 776, 4, 8, 94⟩,
  ⟨973, 777, 4, 8, 102⟩,
  ⟨973, 832, 4, 8, 86⟩,
  ⟨973, 833, 4, 8, 94⟩,
  ⟨973, 836, 4, 8, 92⟩,
  ⟨973, 840, 4, 8, 92⟩,
  ⟨973, 896, 4, 8, 86⟩,
  ⟨973, 897, 4, 8, 94⟩,
  ⟨973, 900, 4, 8, 92⟩]

theorem erdos1011PriceS10A4L5Range973J0Keys : erdos1011PriceS10A4L5Range973J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range973J0Domain 973 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range973J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range973J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range973J0 {R J : Nat}
    (hR : 973 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 904)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range973J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range973J0Keys erdos1011PriceS10A4L5Range973J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range973J0
