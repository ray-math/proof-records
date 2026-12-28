import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range982J0Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 912))
def erdos1011PriceS10A4L7Range982J0Table : List Erdos1011PriceWitness := [
  ⟨982, 2, 6, 4, 48⟩,
  ⟨982, 4, 6, 4, 48⟩,
  ⟨982, 16, 6, 2, 46⟩,
  ⟨982, 18, 6, 4, 76⟩,
  ⟨982, 20, 6, 4, 78⟩,
  ⟨982, 64, 6, 2, 46⟩,
  ⟨982, 66, 6, 4, 78⟩,
  ⟨982, 68, 6, 4, 76⟩,
  ⟨982, 80, 6, 4, 74⟩,
  ⟨982, 82, 6, 4, 96⟩,
  ⟨982, 84, 6, 4, 96⟩,
  ⟨982, 128, 6, 6, 48⟩,
  ⟨982, 130, 4, 6, 78⟩,
  ⟨982, 132, 4, 6, 78⟩,
  ⟨982, 144, 4, 6, 78⟩,
  ⟨982, 146, 4, 6, 92⟩,
  ⟨982, 148, 4, 6, 94⟩,
  ⟨982, 192, 4, 6, 78⟩,
  ⟨982, 194, 4, 6, 94⟩,
  ⟨982, 196, 4, 6, 92⟩,
  ⟨982, 208, 4, 6, 92⟩,
  ⟨982, 210, 4, 6, 102⟩,
  ⟨982, 212, 4, 6, 102⟩,
  ⟨982, 256, 6, 6, 48⟩,
  ⟨982, 258, 4, 6, 78⟩,
  ⟨982, 260, 4, 6, 78⟩,
  ⟨982, 272, 4, 6, 78⟩,
  ⟨982, 274, 4, 6, 92⟩,
  ⟨982, 276, 4, 6, 94⟩,
  ⟨982, 320, 4, 6, 78⟩,
  ⟨982, 322, 4, 6, 94⟩,
  ⟨982, 324, 4, 6, 92⟩,
  ⟨982, 336, 4, 6, 92⟩,
  ⟨982, 338, 4, 6, 102⟩,
  ⟨982, 340, 4, 6, 102⟩,
  ⟨982, 384, 4, 8, 70⟩,
  ⟨982, 386, 4, 8, 84⟩,
  ⟨982, 388, 4, 8, 84⟩,
  ⟨982, 400, 4, 8, 86⟩,
  ⟨982, 402, 4, 8, 92⟩,
  ⟨982, 404, 4, 8, 92⟩,
  ⟨982, 448, 4, 8, 86⟩,
  ⟨982, 450, 4, 8, 92⟩,
  ⟨982, 452, 4, 8, 92⟩,
  ⟨982, 464, 4, 8, 94⟩,
  ⟨982, 512, 6, 6, 48⟩,
  ⟨982, 514, 4, 6, 78⟩,
  ⟨982, 516, 4, 6, 78⟩,
  ⟨982, 528, 4, 6, 78⟩,
  ⟨982, 530, 4, 6, 92⟩,
  ⟨982, 532, 4, 6, 94⟩,
  ⟨982, 576, 4, 6, 78⟩,
  ⟨982, 578, 4, 6, 94⟩,
  ⟨982, 580, 4, 6, 92⟩,
  ⟨982, 592, 4, 6, 92⟩,
  ⟨982, 594, 4, 6, 102⟩,
  ⟨982, 596, 4, 6, 102⟩,
  ⟨982, 640, 4, 8, 70⟩,
  ⟨982, 642, 4, 8, 84⟩,
  ⟨982, 644, 4, 8, 84⟩,
  ⟨982, 656, 4, 8, 86⟩,
  ⟨982, 658, 4, 8, 92⟩,
  ⟨982, 660, 4, 8, 92⟩,
  ⟨982, 704, 4, 8, 86⟩,
  ⟨982, 706, 4, 8, 92⟩,
  ⟨982, 708, 4, 8, 92⟩,
  ⟨982, 720, 4, 8, 94⟩,
  ⟨982, 768, 4, 8, 70⟩,
  ⟨982, 770, 4, 8, 84⟩,
  ⟨982, 772, 4, 8, 84⟩,
  ⟨982, 784, 4, 8, 86⟩,
  ⟨982, 786, 4, 8, 92⟩,
  ⟨982, 788, 4, 8, 92⟩,
  ⟨982, 832, 4, 8, 86⟩,
  ⟨982, 834, 4, 8, 92⟩,
  ⟨982, 836, 4, 8, 92⟩,
  ⟨982, 848, 4, 8, 94⟩,
  ⟨982, 896, 2, 8, 72⟩,
  ⟨982, 898, 2, 8, 70⟩,
  ⟨982, 900, 2, 8, 70⟩]

theorem erdos1011PriceS10A4L7Range982J0Keys : erdos1011PriceS10A4L7Range982J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range982J0Domain 982 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range982J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range982J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range982J0 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 0 ≤ J ∧ J < 912)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range982J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range982J0Keys erdos1011PriceS10A4L7Range982J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range982J0
