import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange971J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 840))
def erdos1011PriceS10A7L5EdgeRange971J0Table : List Erdos1011PriceWitness := [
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
  ⟨971, 192, 5, 8, 82⟩,
  ⟨971, 193, 4, 8, 100⟩,
  ⟨971, 194, 4, 8, 100⟩,
  ⟨971, 200, 4, 8, 100⟩,
  ⟨971, 201, 4, 8, 110⟩,
  ⟨971, 202, 4, 8, 110⟩,
  ⟨971, 256, 6, 6, 50⟩,
  ⟨971, 257, 6, 6, 82⟩,
  ⟨971, 258, 6, 6, 82⟩,
  ⟨971, 264, 6, 6, 80⟩,
  ⟨971, 265, 6, 6, 102⟩,
  ⟨971, 266, 6, 6, 102⟩,
  ⟨971, 320, 5, 8, 82⟩,
  ⟨971, 321, 4, 8, 100⟩,
  ⟨971, 322, 4, 8, 100⟩,
  ⟨971, 328, 4, 8, 100⟩,
  ⟨971, 329, 4, 8, 110⟩,
  ⟨971, 330, 4, 8, 110⟩,
  ⟨971, 384, 5, 8, 82⟩,
  ⟨971, 385, 4, 8, 100⟩,
  ⟨971, 386, 4, 8, 100⟩,
  ⟨971, 392, 4, 8, 100⟩,
  ⟨971, 393, 4, 8, 110⟩,
  ⟨971, 394, 4, 8, 110⟩,
  ⟨971, 448, 4, 10, 94⟩,
  ⟨971, 449, 4, 10, 104⟩,
  ⟨971, 450, 4, 10, 104⟩,
  ⟨971, 456, 4, 10, 104⟩,
  ⟨971, 457, 4, 10, 108⟩,
  ⟨971, 458, 4, 10, 108⟩,
  ⟨971, 512, 6, 6, 50⟩,
  ⟨971, 513, 6, 6, 82⟩,
  ⟨971, 514, 6, 6, 82⟩,
  ⟨971, 520, 6, 6, 80⟩,
  ⟨971, 521, 6, 6, 102⟩,
  ⟨971, 522, 6, 6, 102⟩,
  ⟨971, 576, 5, 8, 82⟩,
  ⟨971, 577, 4, 8, 100⟩,
  ⟨971, 578, 4, 8, 100⟩,
  ⟨971, 584, 4, 8, 100⟩,
  ⟨971, 585, 4, 8, 110⟩,
  ⟨971, 586, 4, 8, 110⟩,
  ⟨971, 640, 5, 8, 82⟩,
  ⟨971, 641, 4, 8, 100⟩,
  ⟨971, 642, 4, 8, 100⟩,
  ⟨971, 648, 4, 8, 100⟩,
  ⟨971, 649, 4, 8, 110⟩,
  ⟨971, 650, 4, 8, 110⟩,
  ⟨971, 704, 4, 10, 94⟩,
  ⟨971, 705, 4, 10, 104⟩,
  ⟨971, 706, 4, 10, 104⟩,
  ⟨971, 712, 4, 10, 104⟩,
  ⟨971, 713, 4, 10, 108⟩,
  ⟨971, 714, 4, 10, 108⟩,
  ⟨971, 768, 5, 8, 82⟩,
  ⟨971, 769, 4, 8, 100⟩,
  ⟨971, 770, 4, 8, 100⟩,
  ⟨971, 776, 4, 8, 100⟩,
  ⟨971, 777, 4, 8, 110⟩,
  ⟨971, 778, 4, 8, 110⟩,
  ⟨971, 832, 4, 10, 94⟩,
  ⟨971, 833, 4, 10, 104⟩,
  ⟨971, 834, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange971J0Keys : erdos1011PriceS10A7L5EdgeRange971J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange971J0Domain 971 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange971J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange971J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange971J0 {R J : Nat}
    (hR : 971 ≤ R ∧ R < 972) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 840)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange971J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange971J0Keys erdos1011PriceS10A7L5EdgeRange971J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange971J0
