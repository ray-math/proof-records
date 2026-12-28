import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange875J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 808))
def erdos1011PriceS10A7L5EdgeRange875J0Table : List Erdos1011PriceWitness := [
  ⟨875, 1, 6, 4, 50⟩,
  ⟨875, 2, 6, 4, 50⟩,
  ⟨875, 8, 6, 2, 48⟩,
  ⟨875, 9, 6, 4, 80⟩,
  ⟨875, 10, 6, 4, 80⟩,
  ⟨875, 32, 6, 6, 50⟩,
  ⟨875, 33, 6, 6, 82⟩,
  ⟨875, 34, 6, 6, 82⟩,
  ⟨875, 40, 6, 6, 80⟩,
  ⟨875, 41, 6, 6, 102⟩,
  ⟨875, 42, 6, 6, 102⟩,
  ⟨875, 64, 6, 6, 50⟩,
  ⟨875, 65, 6, 6, 82⟩,
  ⟨875, 66, 6, 6, 82⟩,
  ⟨875, 72, 6, 6, 80⟩,
  ⟨875, 73, 6, 6, 102⟩,
  ⟨875, 74, 6, 6, 102⟩,
  ⟨875, 96, 5, 8, 82⟩,
  ⟨875, 97, 4, 8, 100⟩,
  ⟨875, 98, 4, 8, 100⟩,
  ⟨875, 104, 4, 8, 100⟩,
  ⟨875, 105, 4, 8, 110⟩,
  ⟨875, 106, 4, 8, 110⟩,
  ⟨875, 256, 6, 6, 50⟩,
  ⟨875, 257, 6, 6, 82⟩,
  ⟨875, 258, 6, 6, 82⟩,
  ⟨875, 264, 6, 6, 80⟩,
  ⟨875, 265, 6, 6, 102⟩,
  ⟨875, 266, 6, 6, 102⟩,
  ⟨875, 288, 5, 8, 82⟩,
  ⟨875, 289, 4, 8, 100⟩,
  ⟨875, 290, 4, 8, 100⟩,
  ⟨875, 296, 4, 8, 100⟩,
  ⟨875, 297, 4, 8, 110⟩,
  ⟨875, 298, 4, 8, 110⟩,
  ⟨875, 320, 5, 8, 82⟩,
  ⟨875, 321, 4, 8, 100⟩,
  ⟨875, 322, 4, 8, 100⟩,
  ⟨875, 328, 4, 8, 100⟩,
  ⟨875, 329, 4, 8, 110⟩,
  ⟨875, 330, 4, 8, 110⟩,
  ⟨875, 352, 4, 10, 94⟩,
  ⟨875, 353, 4, 10, 104⟩,
  ⟨875, 354, 4, 10, 104⟩,
  ⟨875, 360, 4, 10, 104⟩,
  ⟨875, 361, 4, 10, 108⟩,
  ⟨875, 362, 4, 10, 108⟩,
  ⟨875, 512, 6, 6, 50⟩,
  ⟨875, 513, 6, 6, 82⟩,
  ⟨875, 514, 6, 6, 82⟩,
  ⟨875, 520, 6, 6, 80⟩,
  ⟨875, 521, 6, 6, 102⟩,
  ⟨875, 522, 6, 6, 102⟩,
  ⟨875, 544, 5, 8, 82⟩,
  ⟨875, 545, 4, 8, 100⟩,
  ⟨875, 546, 4, 8, 100⟩,
  ⟨875, 552, 4, 8, 100⟩,
  ⟨875, 553, 4, 8, 110⟩,
  ⟨875, 554, 4, 8, 110⟩,
  ⟨875, 576, 5, 8, 82⟩,
  ⟨875, 577, 4, 8, 100⟩,
  ⟨875, 578, 4, 8, 100⟩,
  ⟨875, 584, 4, 8, 100⟩,
  ⟨875, 585, 4, 8, 110⟩,
  ⟨875, 586, 4, 8, 110⟩,
  ⟨875, 608, 4, 10, 94⟩,
  ⟨875, 609, 4, 10, 104⟩,
  ⟨875, 610, 4, 10, 104⟩,
  ⟨875, 616, 4, 10, 104⟩,
  ⟨875, 617, 4, 10, 108⟩,
  ⟨875, 618, 4, 10, 108⟩,
  ⟨875, 768, 5, 8, 82⟩,
  ⟨875, 769, 4, 8, 100⟩,
  ⟨875, 770, 4, 8, 100⟩,
  ⟨875, 776, 4, 8, 100⟩,
  ⟨875, 777, 4, 8, 110⟩,
  ⟨875, 778, 4, 8, 110⟩,
  ⟨875, 800, 4, 10, 94⟩,
  ⟨875, 801, 4, 10, 104⟩,
  ⟨875, 802, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange875J0Keys : erdos1011PriceS10A7L5EdgeRange875J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange875J0Domain 875 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange875J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange875J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange875J0 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 808)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange875J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange875J0Keys erdos1011PriceS10A7L5EdgeRange875J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange875J0
