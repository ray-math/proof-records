import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange749J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 677))
def erdos1011PriceS10A7L5EdgeRange749J0Table : List Erdos1011PriceWitness := [
  ⟨749, 1, 6, 2, 48⟩,
  ⟨749, 4, 6, 4, 50⟩,
  ⟨749, 5, 6, 4, 80⟩,
  ⟨749, 8, 6, 4, 50⟩,
  ⟨749, 9, 6, 4, 80⟩,
  ⟨749, 32, 6, 6, 50⟩,
  ⟨749, 33, 6, 6, 80⟩,
  ⟨749, 36, 6, 6, 82⟩,
  ⟨749, 37, 6, 6, 102⟩,
  ⟨749, 40, 6, 6, 82⟩,
  ⟨749, 41, 6, 6, 102⟩,
  ⟨749, 64, 6, 6, 50⟩,
  ⟨749, 65, 6, 6, 80⟩,
  ⟨749, 68, 6, 6, 82⟩,
  ⟨749, 69, 6, 6, 102⟩,
  ⟨749, 72, 6, 6, 82⟩,
  ⟨749, 73, 6, 6, 102⟩,
  ⟨749, 96, 5, 8, 82⟩,
  ⟨749, 97, 4, 8, 100⟩,
  ⟨749, 100, 4, 8, 100⟩,
  ⟨749, 101, 4, 8, 110⟩,
  ⟨749, 104, 4, 8, 100⟩,
  ⟨749, 105, 4, 8, 110⟩,
  ⟨749, 128, 6, 6, 50⟩,
  ⟨749, 129, 6, 6, 80⟩,
  ⟨749, 132, 6, 6, 82⟩,
  ⟨749, 133, 6, 6, 102⟩,
  ⟨749, 136, 6, 6, 82⟩,
  ⟨749, 137, 6, 6, 102⟩,
  ⟨749, 160, 5, 8, 82⟩,
  ⟨749, 161, 4, 8, 100⟩,
  ⟨749, 164, 4, 8, 100⟩,
  ⟨749, 165, 4, 8, 110⟩,
  ⟨749, 168, 4, 8, 100⟩,
  ⟨749, 169, 4, 8, 110⟩,
  ⟨749, 192, 5, 8, 82⟩,
  ⟨749, 193, 4, 8, 100⟩,
  ⟨749, 196, 4, 8, 100⟩,
  ⟨749, 197, 4, 8, 110⟩,
  ⟨749, 200, 4, 8, 100⟩,
  ⟨749, 201, 4, 8, 110⟩,
  ⟨749, 224, 4, 10, 94⟩,
  ⟨749, 225, 4, 10, 104⟩,
  ⟨749, 228, 4, 10, 104⟩,
  ⟨749, 229, 4, 10, 108⟩,
  ⟨749, 232, 4, 10, 104⟩,
  ⟨749, 233, 4, 10, 108⟩,
  ⟨749, 512, 6, 6, 50⟩,
  ⟨749, 513, 6, 6, 80⟩,
  ⟨749, 516, 6, 6, 82⟩,
  ⟨749, 517, 6, 6, 102⟩,
  ⟨749, 520, 6, 6, 82⟩,
  ⟨749, 521, 6, 6, 102⟩,
  ⟨749, 544, 5, 8, 82⟩,
  ⟨749, 545, 4, 8, 100⟩,
  ⟨749, 548, 4, 8, 100⟩,
  ⟨749, 549, 4, 8, 110⟩,
  ⟨749, 552, 4, 8, 100⟩,
  ⟨749, 553, 4, 8, 110⟩,
  ⟨749, 576, 5, 8, 82⟩,
  ⟨749, 577, 4, 8, 100⟩,
  ⟨749, 580, 4, 8, 100⟩,
  ⟨749, 581, 4, 8, 110⟩,
  ⟨749, 584, 4, 8, 100⟩,
  ⟨749, 585, 4, 8, 110⟩,
  ⟨749, 608, 4, 10, 94⟩,
  ⟨749, 609, 4, 10, 104⟩,
  ⟨749, 612, 4, 10, 104⟩,
  ⟨749, 613, 4, 10, 108⟩,
  ⟨749, 616, 4, 10, 104⟩,
  ⟨749, 617, 4, 10, 108⟩,
  ⟨749, 640, 5, 8, 82⟩,
  ⟨749, 641, 4, 8, 100⟩,
  ⟨749, 644, 4, 8, 100⟩,
  ⟨749, 645, 4, 8, 110⟩,
  ⟨749, 648, 4, 8, 100⟩,
  ⟨749, 649, 4, 8, 110⟩,
  ⟨749, 672, 4, 10, 94⟩,
  ⟨749, 673, 4, 10, 104⟩,
  ⟨749, 676, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange749J0Keys : erdos1011PriceS10A7L5EdgeRange749J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange749J0Domain 749 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange749J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange749J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange749J0 {R J : Nat}
    (hR : 749 ≤ R ∧ R < 750) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 677)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange749J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange749J0Keys erdos1011PriceS10A7L5EdgeRange749J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange749J0
