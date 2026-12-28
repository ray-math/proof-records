import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange886J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 816))
def erdos1011PriceS10A7L5EdgeRange886J0Table : List Erdos1011PriceWitness := [
  ⟨886, 2, 6, 4, 50⟩,
  ⟨886, 4, 6, 4, 50⟩,
  ⟨886, 16, 6, 2, 48⟩,
  ⟨886, 18, 6, 4, 80⟩,
  ⟨886, 20, 6, 4, 80⟩,
  ⟨886, 32, 6, 6, 50⟩,
  ⟨886, 34, 6, 6, 82⟩,
  ⟨886, 36, 6, 6, 82⟩,
  ⟨886, 48, 6, 6, 80⟩,
  ⟨886, 50, 6, 6, 102⟩,
  ⟨886, 52, 6, 6, 102⟩,
  ⟨886, 64, 6, 6, 50⟩,
  ⟨886, 66, 6, 6, 82⟩,
  ⟨886, 68, 6, 6, 82⟩,
  ⟨886, 80, 6, 6, 80⟩,
  ⟨886, 82, 6, 6, 102⟩,
  ⟨886, 84, 6, 6, 102⟩,
  ⟨886, 96, 5, 8, 82⟩,
  ⟨886, 98, 4, 8, 100⟩,
  ⟨886, 100, 4, 8, 100⟩,
  ⟨886, 112, 4, 8, 100⟩,
  ⟨886, 114, 4, 8, 110⟩,
  ⟨886, 116, 4, 8, 110⟩,
  ⟨886, 256, 6, 6, 50⟩,
  ⟨886, 258, 6, 6, 82⟩,
  ⟨886, 260, 6, 6, 82⟩,
  ⟨886, 272, 6, 6, 80⟩,
  ⟨886, 274, 6, 6, 102⟩,
  ⟨886, 276, 6, 6, 102⟩,
  ⟨886, 288, 5, 8, 82⟩,
  ⟨886, 290, 4, 8, 100⟩,
  ⟨886, 292, 4, 8, 100⟩,
  ⟨886, 304, 4, 8, 100⟩,
  ⟨886, 306, 4, 8, 110⟩,
  ⟨886, 308, 4, 8, 110⟩,
  ⟨886, 320, 5, 8, 82⟩,
  ⟨886, 322, 4, 8, 100⟩,
  ⟨886, 324, 4, 8, 100⟩,
  ⟨886, 336, 4, 8, 100⟩,
  ⟨886, 338, 4, 8, 110⟩,
  ⟨886, 340, 4, 8, 110⟩,
  ⟨886, 352, 4, 10, 94⟩,
  ⟨886, 354, 4, 10, 104⟩,
  ⟨886, 356, 4, 10, 104⟩,
  ⟨886, 368, 4, 10, 104⟩,
  ⟨886, 370, 4, 10, 108⟩,
  ⟨886, 372, 4, 10, 108⟩,
  ⟨886, 512, 6, 6, 50⟩,
  ⟨886, 514, 6, 6, 82⟩,
  ⟨886, 516, 6, 6, 82⟩,
  ⟨886, 528, 6, 6, 80⟩,
  ⟨886, 530, 6, 6, 102⟩,
  ⟨886, 532, 6, 6, 102⟩,
  ⟨886, 544, 5, 8, 82⟩,
  ⟨886, 546, 4, 8, 100⟩,
  ⟨886, 548, 4, 8, 100⟩,
  ⟨886, 560, 4, 8, 100⟩,
  ⟨886, 562, 4, 8, 110⟩,
  ⟨886, 564, 4, 8, 110⟩,
  ⟨886, 576, 5, 8, 82⟩,
  ⟨886, 578, 4, 8, 100⟩,
  ⟨886, 580, 4, 8, 100⟩,
  ⟨886, 592, 4, 8, 100⟩,
  ⟨886, 594, 4, 8, 110⟩,
  ⟨886, 596, 4, 8, 110⟩,
  ⟨886, 608, 4, 10, 94⟩,
  ⟨886, 610, 4, 10, 104⟩,
  ⟨886, 612, 4, 10, 104⟩,
  ⟨886, 624, 4, 10, 104⟩,
  ⟨886, 626, 4, 10, 108⟩,
  ⟨886, 628, 4, 10, 108⟩,
  ⟨886, 768, 5, 8, 82⟩,
  ⟨886, 770, 4, 8, 100⟩,
  ⟨886, 772, 4, 8, 100⟩,
  ⟨886, 784, 4, 8, 100⟩,
  ⟨886, 786, 4, 8, 110⟩,
  ⟨886, 788, 4, 8, 110⟩,
  ⟨886, 800, 4, 10, 94⟩,
  ⟨886, 802, 4, 10, 104⟩,
  ⟨886, 804, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange886J0Keys : erdos1011PriceS10A7L5EdgeRange886J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange886J0Domain 886 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange886J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange886J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange886J0 {R J : Nat}
    (hR : 886 ≤ R ∧ R < 887) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 816)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange886J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange886J0Keys erdos1011PriceS10A7L5EdgeRange886J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange886J0
