import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange758J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 688))
def erdos1011PriceS10A7L5EdgeRange758J0Table : List Erdos1011PriceWitness := [
  ⟨758, 2, 6, 4, 50⟩,
  ⟨758, 4, 6, 4, 50⟩,
  ⟨758, 16, 6, 2, 48⟩,
  ⟨758, 18, 6, 4, 80⟩,
  ⟨758, 20, 6, 4, 80⟩,
  ⟨758, 32, 6, 6, 50⟩,
  ⟨758, 34, 6, 6, 82⟩,
  ⟨758, 36, 6, 6, 82⟩,
  ⟨758, 48, 6, 6, 80⟩,
  ⟨758, 50, 6, 6, 102⟩,
  ⟨758, 52, 6, 6, 102⟩,
  ⟨758, 64, 6, 6, 50⟩,
  ⟨758, 66, 6, 6, 82⟩,
  ⟨758, 68, 6, 6, 82⟩,
  ⟨758, 80, 6, 6, 80⟩,
  ⟨758, 82, 6, 6, 102⟩,
  ⟨758, 84, 6, 6, 102⟩,
  ⟨758, 96, 5, 8, 82⟩,
  ⟨758, 98, 4, 8, 100⟩,
  ⟨758, 100, 4, 8, 100⟩,
  ⟨758, 112, 4, 8, 100⟩,
  ⟨758, 114, 4, 8, 110⟩,
  ⟨758, 116, 4, 8, 110⟩,
  ⟨758, 128, 6, 6, 50⟩,
  ⟨758, 130, 6, 6, 82⟩,
  ⟨758, 132, 6, 6, 82⟩,
  ⟨758, 144, 6, 6, 80⟩,
  ⟨758, 146, 6, 6, 102⟩,
  ⟨758, 148, 6, 6, 102⟩,
  ⟨758, 160, 5, 8, 82⟩,
  ⟨758, 162, 4, 8, 100⟩,
  ⟨758, 164, 4, 8, 100⟩,
  ⟨758, 176, 4, 8, 100⟩,
  ⟨758, 178, 4, 8, 110⟩,
  ⟨758, 180, 4, 8, 110⟩,
  ⟨758, 192, 5, 8, 82⟩,
  ⟨758, 194, 4, 8, 100⟩,
  ⟨758, 196, 4, 8, 100⟩,
  ⟨758, 208, 4, 8, 100⟩,
  ⟨758, 210, 4, 8, 110⟩,
  ⟨758, 212, 4, 8, 110⟩,
  ⟨758, 224, 4, 10, 94⟩,
  ⟨758, 226, 4, 10, 104⟩,
  ⟨758, 228, 4, 10, 104⟩,
  ⟨758, 240, 4, 10, 104⟩,
  ⟨758, 242, 4, 10, 108⟩,
  ⟨758, 244, 4, 10, 108⟩,
  ⟨758, 512, 6, 6, 50⟩,
  ⟨758, 514, 6, 6, 82⟩,
  ⟨758, 516, 6, 6, 82⟩,
  ⟨758, 528, 6, 6, 80⟩,
  ⟨758, 530, 6, 6, 102⟩,
  ⟨758, 532, 6, 6, 102⟩,
  ⟨758, 544, 5, 8, 82⟩,
  ⟨758, 546, 4, 8, 100⟩,
  ⟨758, 548, 4, 8, 100⟩,
  ⟨758, 560, 4, 8, 100⟩,
  ⟨758, 562, 4, 8, 110⟩,
  ⟨758, 564, 4, 8, 110⟩,
  ⟨758, 576, 5, 8, 82⟩,
  ⟨758, 578, 4, 8, 100⟩,
  ⟨758, 580, 4, 8, 100⟩,
  ⟨758, 592, 4, 8, 100⟩,
  ⟨758, 594, 4, 8, 110⟩,
  ⟨758, 596, 4, 8, 110⟩,
  ⟨758, 608, 4, 10, 94⟩,
  ⟨758, 610, 4, 10, 104⟩,
  ⟨758, 612, 4, 10, 104⟩,
  ⟨758, 624, 4, 10, 104⟩,
  ⟨758, 626, 4, 10, 108⟩,
  ⟨758, 628, 4, 10, 108⟩,
  ⟨758, 640, 5, 8, 82⟩,
  ⟨758, 642, 4, 8, 100⟩,
  ⟨758, 644, 4, 8, 100⟩,
  ⟨758, 656, 4, 8, 100⟩,
  ⟨758, 658, 4, 8, 110⟩,
  ⟨758, 660, 4, 8, 110⟩,
  ⟨758, 672, 4, 10, 94⟩,
  ⟨758, 674, 4, 10, 104⟩,
  ⟨758, 676, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange758J0Keys : erdos1011PriceS10A7L5EdgeRange758J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange758J0Domain 758 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange758J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange758J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange758J0 {R J : Nat}
    (hR : 758 ≤ R ∧ R < 759) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 688)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange758J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange758J0Keys erdos1011PriceS10A7L5EdgeRange758J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange758J0
