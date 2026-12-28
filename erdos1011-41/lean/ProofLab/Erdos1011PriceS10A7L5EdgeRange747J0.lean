import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange747J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 680))
def erdos1011PriceS10A7L5EdgeRange747J0Table : List Erdos1011PriceWitness := [
  ⟨747, 1, 6, 4, 50⟩,
  ⟨747, 2, 6, 4, 50⟩,
  ⟨747, 8, 6, 2, 48⟩,
  ⟨747, 9, 6, 4, 80⟩,
  ⟨747, 10, 6, 4, 80⟩,
  ⟨747, 32, 6, 6, 50⟩,
  ⟨747, 33, 6, 6, 82⟩,
  ⟨747, 34, 6, 6, 82⟩,
  ⟨747, 40, 6, 6, 80⟩,
  ⟨747, 41, 6, 6, 102⟩,
  ⟨747, 42, 6, 6, 102⟩,
  ⟨747, 64, 6, 6, 50⟩,
  ⟨747, 65, 6, 6, 82⟩,
  ⟨747, 66, 6, 6, 82⟩,
  ⟨747, 72, 6, 6, 80⟩,
  ⟨747, 73, 6, 6, 102⟩,
  ⟨747, 74, 6, 6, 102⟩,
  ⟨747, 96, 5, 8, 82⟩,
  ⟨747, 97, 4, 8, 100⟩,
  ⟨747, 98, 4, 8, 100⟩,
  ⟨747, 104, 4, 8, 100⟩,
  ⟨747, 105, 4, 8, 110⟩,
  ⟨747, 106, 4, 8, 110⟩,
  ⟨747, 128, 6, 6, 50⟩,
  ⟨747, 129, 6, 6, 82⟩,
  ⟨747, 130, 6, 6, 82⟩,
  ⟨747, 136, 6, 6, 80⟩,
  ⟨747, 137, 6, 6, 102⟩,
  ⟨747, 138, 6, 6, 102⟩,
  ⟨747, 160, 5, 8, 82⟩,
  ⟨747, 161, 4, 8, 100⟩,
  ⟨747, 162, 4, 8, 100⟩,
  ⟨747, 168, 4, 8, 100⟩,
  ⟨747, 169, 4, 8, 110⟩,
  ⟨747, 170, 4, 8, 110⟩,
  ⟨747, 192, 5, 8, 82⟩,
  ⟨747, 193, 4, 8, 100⟩,
  ⟨747, 194, 4, 8, 100⟩,
  ⟨747, 200, 4, 8, 100⟩,
  ⟨747, 201, 4, 8, 110⟩,
  ⟨747, 202, 4, 8, 110⟩,
  ⟨747, 224, 4, 10, 94⟩,
  ⟨747, 225, 4, 10, 104⟩,
  ⟨747, 226, 4, 10, 104⟩,
  ⟨747, 232, 4, 10, 104⟩,
  ⟨747, 233, 4, 10, 108⟩,
  ⟨747, 234, 4, 10, 108⟩,
  ⟨747, 512, 6, 6, 50⟩,
  ⟨747, 513, 6, 6, 82⟩,
  ⟨747, 514, 6, 6, 82⟩,
  ⟨747, 520, 6, 6, 80⟩,
  ⟨747, 521, 6, 6, 102⟩,
  ⟨747, 522, 6, 6, 102⟩,
  ⟨747, 544, 5, 8, 82⟩,
  ⟨747, 545, 4, 8, 100⟩,
  ⟨747, 546, 4, 8, 100⟩,
  ⟨747, 552, 4, 8, 100⟩,
  ⟨747, 553, 4, 8, 110⟩,
  ⟨747, 554, 4, 8, 110⟩,
  ⟨747, 576, 5, 8, 82⟩,
  ⟨747, 577, 4, 8, 100⟩,
  ⟨747, 578, 4, 8, 100⟩,
  ⟨747, 584, 4, 8, 100⟩,
  ⟨747, 585, 4, 8, 110⟩,
  ⟨747, 586, 4, 8, 110⟩,
  ⟨747, 608, 4, 10, 94⟩,
  ⟨747, 609, 4, 10, 104⟩,
  ⟨747, 610, 4, 10, 104⟩,
  ⟨747, 616, 4, 10, 104⟩,
  ⟨747, 617, 4, 10, 108⟩,
  ⟨747, 618, 4, 10, 108⟩,
  ⟨747, 640, 5, 8, 82⟩,
  ⟨747, 641, 4, 8, 100⟩,
  ⟨747, 642, 4, 8, 100⟩,
  ⟨747, 648, 4, 8, 100⟩,
  ⟨747, 649, 4, 8, 110⟩,
  ⟨747, 650, 4, 8, 110⟩,
  ⟨747, 672, 4, 10, 94⟩,
  ⟨747, 673, 4, 10, 104⟩,
  ⟨747, 674, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange747J0Keys : erdos1011PriceS10A7L5EdgeRange747J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange747J0Domain 747 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange747J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange747J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange747J0 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 680)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange747J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange747J0Keys erdos1011PriceS10A7L5EdgeRange747J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange747J0
