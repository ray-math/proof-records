import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range990J0Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 650))
def erdos1011PriceS10A4L5Range990J0Table : List Erdos1011PriceWitness := [
  ⟨990, 2, 4, 2, 44⟩,
  ⟨990, 4, 4, 4, 44⟩,
  ⟨990, 8, 4, 4, 44⟩,
  ⟨990, 10, 4, 4, 70⟩,
  ⟨990, 16, 4, 2, 44⟩,
  ⟨990, 18, 4, 4, 70⟩,
  ⟨990, 20, 4, 4, 70⟩,
  ⟨990, 64, 4, 4, 44⟩,
  ⟨990, 66, 4, 4, 70⟩,
  ⟨990, 68, 4, 6, 70⟩,
  ⟨990, 72, 4, 6, 70⟩,
  ⟨990, 74, 4, 6, 90⟩,
  ⟨990, 80, 4, 4, 70⟩,
  ⟨990, 82, 4, 6, 90⟩,
  ⟨990, 84, 4, 6, 90⟩,
  ⟨990, 128, 4, 4, 44⟩,
  ⟨990, 130, 4, 4, 70⟩,
  ⟨990, 132, 4, 6, 70⟩,
  ⟨990, 136, 4, 6, 70⟩,
  ⟨990, 138, 4, 6, 90⟩,
  ⟨990, 144, 4, 4, 70⟩,
  ⟨990, 146, 4, 6, 90⟩,
  ⟨990, 148, 4, 6, 90⟩,
  ⟨990, 192, 4, 6, 70⟩,
  ⟨990, 194, 4, 6, 90⟩,
  ⟨990, 196, 4, 8, 90⟩,
  ⟨990, 200, 4, 8, 90⟩,
  ⟨990, 202, 3, 8, 102⟩,
  ⟨990, 208, 4, 6, 90⟩,
  ⟨990, 210, 4, 8, 104⟩,
  ⟨990, 212, 3, 8, 102⟩,
  ⟨990, 256, 4, 4, 44⟩,
  ⟨990, 258, 4, 4, 70⟩,
  ⟨990, 260, 4, 6, 70⟩,
  ⟨990, 264, 4, 6, 70⟩,
  ⟨990, 266, 4, 6, 90⟩,
  ⟨990, 272, 4, 4, 70⟩,
  ⟨990, 274, 4, 6, 90⟩,
  ⟨990, 276, 4, 6, 90⟩,
  ⟨990, 320, 4, 6, 70⟩,
  ⟨990, 322, 4, 6, 90⟩,
  ⟨990, 324, 4, 8, 90⟩,
  ⟨990, 328, 4, 8, 90⟩,
  ⟨990, 330, 3, 8, 102⟩,
  ⟨990, 336, 4, 6, 90⟩,
  ⟨990, 338, 4, 8, 104⟩,
  ⟨990, 340, 3, 8, 102⟩,
  ⟨990, 384, 4, 6, 70⟩,
  ⟨990, 386, 4, 6, 90⟩,
  ⟨990, 388, 4, 8, 90⟩,
  ⟨990, 392, 4, 8, 90⟩,
  ⟨990, 394, 3, 8, 102⟩,
  ⟨990, 400, 4, 6, 90⟩,
  ⟨990, 402, 4, 8, 104⟩,
  ⟨990, 404, 3, 8, 102⟩,
  ⟨990, 448, 3, 8, 90⟩,
  ⟨990, 450, 3, 8, 100⟩,
  ⟨990, 452, 3, 8, 94⟩,
  ⟨990, 456, 3, 8, 94⟩,
  ⟨990, 464, 3, 8, 100⟩,
  ⟨990, 512, 4, 4, 44⟩,
  ⟨990, 514, 4, 4, 70⟩,
  ⟨990, 516, 4, 6, 70⟩,
  ⟨990, 520, 4, 6, 70⟩,
  ⟨990, 522, 4, 6, 90⟩,
  ⟨990, 528, 4, 4, 70⟩,
  ⟨990, 530, 4, 6, 90⟩,
  ⟨990, 532, 4, 6, 90⟩,
  ⟨990, 576, 4, 6, 70⟩,
  ⟨990, 578, 4, 6, 90⟩,
  ⟨990, 580, 4, 8, 90⟩,
  ⟨990, 584, 4, 8, 90⟩,
  ⟨990, 586, 3, 8, 102⟩,
  ⟨990, 592, 4, 6, 90⟩,
  ⟨990, 594, 4, 8, 104⟩,
  ⟨990, 596, 3, 8, 102⟩,
  ⟨990, 640, 4, 6, 70⟩,
  ⟨990, 642, 4, 6, 90⟩,
  ⟨990, 644, 4, 8, 90⟩,
  ⟨990, 648, 4, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range990J0Keys : erdos1011PriceS10A4L5Range990J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range990J0Domain 990 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range990J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range990J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range990J0 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 0 ≤ J ∧ J < 650)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range990J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range990J0Keys erdos1011PriceS10A4L5Range990J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range990J0
