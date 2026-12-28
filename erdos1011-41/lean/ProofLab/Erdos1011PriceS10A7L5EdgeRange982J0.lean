import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange982J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 848))
def erdos1011PriceS10A7L5EdgeRange982J0Table : List Erdos1011PriceWitness := [
  ⟨982, 2, 6, 4, 50⟩,
  ⟨982, 4, 6, 4, 50⟩,
  ⟨982, 16, 6, 2, 48⟩,
  ⟨982, 18, 6, 4, 80⟩,
  ⟨982, 20, 6, 4, 80⟩,
  ⟨982, 64, 6, 6, 50⟩,
  ⟨982, 66, 6, 6, 82⟩,
  ⟨982, 68, 6, 6, 82⟩,
  ⟨982, 80, 6, 6, 80⟩,
  ⟨982, 82, 6, 6, 102⟩,
  ⟨982, 84, 6, 6, 102⟩,
  ⟨982, 128, 6, 6, 50⟩,
  ⟨982, 130, 6, 6, 82⟩,
  ⟨982, 132, 6, 6, 82⟩,
  ⟨982, 144, 6, 6, 80⟩,
  ⟨982, 146, 6, 6, 102⟩,
  ⟨982, 148, 6, 6, 102⟩,
  ⟨982, 192, 5, 8, 82⟩,
  ⟨982, 194, 4, 8, 100⟩,
  ⟨982, 196, 4, 8, 100⟩,
  ⟨982, 208, 4, 8, 100⟩,
  ⟨982, 210, 4, 8, 110⟩,
  ⟨982, 212, 4, 8, 110⟩,
  ⟨982, 256, 6, 6, 50⟩,
  ⟨982, 258, 6, 6, 82⟩,
  ⟨982, 260, 6, 6, 82⟩,
  ⟨982, 272, 6, 6, 80⟩,
  ⟨982, 274, 6, 6, 102⟩,
  ⟨982, 276, 6, 6, 102⟩,
  ⟨982, 320, 5, 8, 82⟩,
  ⟨982, 322, 4, 8, 100⟩,
  ⟨982, 324, 4, 8, 100⟩,
  ⟨982, 336, 4, 8, 100⟩,
  ⟨982, 338, 4, 8, 110⟩,
  ⟨982, 340, 4, 8, 110⟩,
  ⟨982, 384, 5, 8, 82⟩,
  ⟨982, 386, 4, 8, 100⟩,
  ⟨982, 388, 4, 8, 100⟩,
  ⟨982, 400, 4, 8, 100⟩,
  ⟨982, 402, 4, 8, 110⟩,
  ⟨982, 404, 4, 8, 110⟩,
  ⟨982, 448, 4, 10, 94⟩,
  ⟨982, 450, 4, 10, 104⟩,
  ⟨982, 452, 4, 10, 104⟩,
  ⟨982, 464, 4, 10, 104⟩,
  ⟨982, 466, 4, 10, 108⟩,
  ⟨982, 468, 4, 10, 108⟩,
  ⟨982, 512, 6, 6, 50⟩,
  ⟨982, 514, 6, 6, 82⟩,
  ⟨982, 516, 6, 6, 82⟩,
  ⟨982, 528, 6, 6, 80⟩,
  ⟨982, 530, 6, 6, 102⟩,
  ⟨982, 532, 6, 6, 102⟩,
  ⟨982, 576, 5, 8, 82⟩,
  ⟨982, 578, 4, 8, 100⟩,
  ⟨982, 580, 4, 8, 100⟩,
  ⟨982, 592, 4, 8, 100⟩,
  ⟨982, 594, 4, 8, 110⟩,
  ⟨982, 596, 4, 8, 110⟩,
  ⟨982, 640, 5, 8, 82⟩,
  ⟨982, 642, 4, 8, 100⟩,
  ⟨982, 644, 4, 8, 100⟩,
  ⟨982, 656, 4, 8, 100⟩,
  ⟨982, 658, 4, 8, 110⟩,
  ⟨982, 660, 4, 8, 110⟩,
  ⟨982, 704, 4, 10, 94⟩,
  ⟨982, 706, 4, 10, 104⟩,
  ⟨982, 708, 4, 10, 104⟩,
  ⟨982, 720, 4, 10, 104⟩,
  ⟨982, 722, 4, 10, 108⟩,
  ⟨982, 724, 4, 10, 108⟩,
  ⟨982, 768, 5, 8, 82⟩,
  ⟨982, 770, 4, 8, 100⟩,
  ⟨982, 772, 4, 8, 100⟩,
  ⟨982, 784, 4, 8, 100⟩,
  ⟨982, 786, 4, 8, 110⟩,
  ⟨982, 788, 4, 8, 110⟩,
  ⟨982, 832, 4, 10, 94⟩,
  ⟨982, 834, 4, 10, 104⟩,
  ⟨982, 836, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange982J0Keys : erdos1011PriceS10A7L5EdgeRange982J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange982J0Domain 982 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange982J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange982J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange982J0 {R J : Nat}
    (hR : 982 ≤ R ∧ R < 983) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 848)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange982J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange982J0Keys erdos1011PriceS10A7L5EdgeRange982J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange982J0
