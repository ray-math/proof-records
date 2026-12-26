import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange981J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 837))
def erdos1011PriceS10A7L5EdgeRange981J0Table : List Erdos1011PriceWitness := [
  ⟨981, 1, 6, 4, 50⟩,
  ⟨981, 4, 6, 2, 48⟩,
  ⟨981, 5, 6, 4, 80⟩,
  ⟨981, 16, 6, 4, 50⟩,
  ⟨981, 20, 6, 4, 80⟩,
  ⟨981, 64, 6, 6, 50⟩,
  ⟨981, 65, 6, 6, 82⟩,
  ⟨981, 68, 6, 6, 80⟩,
  ⟨981, 69, 6, 6, 102⟩,
  ⟨981, 80, 6, 6, 82⟩,
  ⟨981, 84, 6, 6, 102⟩,
  ⟨981, 128, 6, 6, 50⟩,
  ⟨981, 129, 6, 6, 82⟩,
  ⟨981, 132, 6, 6, 80⟩,
  ⟨981, 133, 6, 6, 102⟩,
  ⟨981, 144, 6, 6, 82⟩,
  ⟨981, 148, 6, 6, 102⟩,
  ⟨981, 192, 5, 8, 82⟩,
  ⟨981, 193, 4, 8, 100⟩,
  ⟨981, 196, 4, 8, 100⟩,
  ⟨981, 197, 4, 8, 110⟩,
  ⟨981, 208, 4, 8, 100⟩,
  ⟨981, 212, 4, 8, 110⟩,
  ⟨981, 256, 6, 6, 50⟩,
  ⟨981, 257, 6, 6, 82⟩,
  ⟨981, 260, 6, 6, 80⟩,
  ⟨981, 261, 6, 6, 102⟩,
  ⟨981, 272, 6, 6, 82⟩,
  ⟨981, 276, 6, 6, 102⟩,
  ⟨981, 320, 5, 8, 82⟩,
  ⟨981, 321, 4, 8, 100⟩,
  ⟨981, 324, 4, 8, 100⟩,
  ⟨981, 325, 4, 8, 110⟩,
  ⟨981, 336, 4, 8, 100⟩,
  ⟨981, 340, 4, 8, 110⟩,
  ⟨981, 384, 5, 8, 82⟩,
  ⟨981, 385, 4, 8, 100⟩,
  ⟨981, 388, 4, 8, 100⟩,
  ⟨981, 389, 4, 8, 110⟩,
  ⟨981, 400, 4, 8, 100⟩,
  ⟨981, 404, 4, 8, 110⟩,
  ⟨981, 448, 4, 10, 94⟩,
  ⟨981, 449, 4, 10, 104⟩,
  ⟨981, 452, 4, 10, 104⟩,
  ⟨981, 453, 4, 10, 108⟩,
  ⟨981, 464, 4, 10, 104⟩,
  ⟨981, 468, 4, 10, 108⟩,
  ⟨981, 512, 6, 6, 50⟩,
  ⟨981, 513, 6, 6, 82⟩,
  ⟨981, 516, 6, 6, 80⟩,
  ⟨981, 517, 6, 6, 102⟩,
  ⟨981, 528, 6, 6, 82⟩,
  ⟨981, 532, 6, 6, 102⟩,
  ⟨981, 576, 5, 8, 82⟩,
  ⟨981, 577, 4, 8, 100⟩,
  ⟨981, 580, 4, 8, 100⟩,
  ⟨981, 581, 4, 8, 110⟩,
  ⟨981, 592, 4, 8, 100⟩,
  ⟨981, 596, 4, 8, 110⟩,
  ⟨981, 640, 5, 8, 82⟩,
  ⟨981, 641, 4, 8, 100⟩,
  ⟨981, 644, 4, 8, 100⟩,
  ⟨981, 645, 4, 8, 110⟩,
  ⟨981, 656, 4, 8, 100⟩,
  ⟨981, 660, 4, 8, 110⟩,
  ⟨981, 704, 4, 10, 94⟩,
  ⟨981, 705, 4, 10, 104⟩,
  ⟨981, 708, 4, 10, 104⟩,
  ⟨981, 709, 4, 10, 108⟩,
  ⟨981, 720, 4, 10, 104⟩,
  ⟨981, 724, 4, 10, 108⟩,
  ⟨981, 768, 5, 8, 82⟩,
  ⟨981, 769, 4, 8, 100⟩,
  ⟨981, 772, 4, 8, 100⟩,
  ⟨981, 773, 4, 8, 110⟩,
  ⟨981, 784, 4, 8, 100⟩,
  ⟨981, 788, 4, 8, 110⟩,
  ⟨981, 832, 4, 10, 94⟩,
  ⟨981, 833, 4, 10, 104⟩,
  ⟨981, 836, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange981J0Keys : erdos1011PriceS10A7L5EdgeRange981J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange981J0Domain 981 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange981J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange981J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange981J0 {R J : Nat}
    (hR : 981 ≤ R ∧ R < 982) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 837)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange981J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange981J0Keys erdos1011PriceS10A7L5EdgeRange981J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange981J0
