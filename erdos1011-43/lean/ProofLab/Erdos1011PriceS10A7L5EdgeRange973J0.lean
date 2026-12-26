import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange973J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 837))
def erdos1011PriceS10A7L5EdgeRange973J0Table : List Erdos1011PriceWitness := [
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
  ⟨973, 192, 5, 8, 82⟩,
  ⟨973, 193, 4, 8, 100⟩,
  ⟨973, 196, 4, 8, 100⟩,
  ⟨973, 197, 4, 8, 110⟩,
  ⟨973, 200, 4, 8, 100⟩,
  ⟨973, 201, 4, 8, 110⟩,
  ⟨973, 256, 6, 6, 50⟩,
  ⟨973, 257, 6, 6, 80⟩,
  ⟨973, 260, 6, 6, 82⟩,
  ⟨973, 261, 6, 6, 102⟩,
  ⟨973, 264, 6, 6, 82⟩,
  ⟨973, 265, 6, 6, 102⟩,
  ⟨973, 320, 5, 8, 82⟩,
  ⟨973, 321, 4, 8, 100⟩,
  ⟨973, 324, 4, 8, 100⟩,
  ⟨973, 325, 4, 8, 110⟩,
  ⟨973, 328, 4, 8, 100⟩,
  ⟨973, 329, 4, 8, 110⟩,
  ⟨973, 384, 5, 8, 82⟩,
  ⟨973, 385, 4, 8, 100⟩,
  ⟨973, 388, 4, 8, 100⟩,
  ⟨973, 389, 4, 8, 110⟩,
  ⟨973, 392, 4, 8, 100⟩,
  ⟨973, 393, 4, 8, 110⟩,
  ⟨973, 448, 4, 10, 94⟩,
  ⟨973, 449, 4, 10, 104⟩,
  ⟨973, 452, 4, 10, 104⟩,
  ⟨973, 453, 4, 10, 108⟩,
  ⟨973, 456, 4, 10, 104⟩,
  ⟨973, 457, 4, 10, 108⟩,
  ⟨973, 512, 6, 6, 50⟩,
  ⟨973, 513, 6, 6, 80⟩,
  ⟨973, 516, 6, 6, 82⟩,
  ⟨973, 517, 6, 6, 102⟩,
  ⟨973, 520, 6, 6, 82⟩,
  ⟨973, 521, 6, 6, 102⟩,
  ⟨973, 576, 5, 8, 82⟩,
  ⟨973, 577, 4, 8, 100⟩,
  ⟨973, 580, 4, 8, 100⟩,
  ⟨973, 581, 4, 8, 110⟩,
  ⟨973, 584, 4, 8, 100⟩,
  ⟨973, 585, 4, 8, 110⟩,
  ⟨973, 640, 5, 8, 82⟩,
  ⟨973, 641, 4, 8, 100⟩,
  ⟨973, 644, 4, 8, 100⟩,
  ⟨973, 645, 4, 8, 110⟩,
  ⟨973, 648, 4, 8, 100⟩,
  ⟨973, 649, 4, 8, 110⟩,
  ⟨973, 704, 4, 10, 94⟩,
  ⟨973, 705, 4, 10, 104⟩,
  ⟨973, 708, 4, 10, 104⟩,
  ⟨973, 709, 4, 10, 108⟩,
  ⟨973, 712, 4, 10, 104⟩,
  ⟨973, 713, 4, 10, 108⟩,
  ⟨973, 768, 5, 8, 82⟩,
  ⟨973, 769, 4, 8, 100⟩,
  ⟨973, 772, 4, 8, 100⟩,
  ⟨973, 773, 4, 8, 110⟩,
  ⟨973, 776, 4, 8, 100⟩,
  ⟨973, 777, 4, 8, 110⟩,
  ⟨973, 832, 4, 10, 94⟩,
  ⟨973, 833, 4, 10, 104⟩,
  ⟨973, 836, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange973J0Keys : erdos1011PriceS10A7L5EdgeRange973J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange973J0Domain 973 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange973J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange973J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange973J0 {R J : Nat}
    (hR : 973 ≤ R ∧ R < 974) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 837)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange973J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange973J0Keys erdos1011PriceS10A7L5EdgeRange973J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange973J0
