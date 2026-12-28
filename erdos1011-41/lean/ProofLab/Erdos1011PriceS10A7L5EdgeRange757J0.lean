import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange757J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 677))
def erdos1011PriceS10A7L5EdgeRange757J0Table : List Erdos1011PriceWitness := [
  ⟨757, 1, 6, 4, 50⟩,
  ⟨757, 4, 6, 2, 48⟩,
  ⟨757, 5, 6, 4, 80⟩,
  ⟨757, 16, 6, 4, 50⟩,
  ⟨757, 20, 6, 4, 80⟩,
  ⟨757, 32, 6, 6, 50⟩,
  ⟨757, 33, 6, 6, 82⟩,
  ⟨757, 36, 6, 6, 80⟩,
  ⟨757, 37, 6, 6, 102⟩,
  ⟨757, 48, 6, 6, 82⟩,
  ⟨757, 52, 6, 6, 102⟩,
  ⟨757, 64, 6, 6, 50⟩,
  ⟨757, 65, 6, 6, 82⟩,
  ⟨757, 68, 6, 6, 80⟩,
  ⟨757, 69, 6, 6, 102⟩,
  ⟨757, 80, 6, 6, 82⟩,
  ⟨757, 84, 6, 6, 102⟩,
  ⟨757, 96, 5, 8, 82⟩,
  ⟨757, 97, 4, 8, 100⟩,
  ⟨757, 100, 4, 8, 100⟩,
  ⟨757, 101, 4, 8, 110⟩,
  ⟨757, 112, 4, 8, 100⟩,
  ⟨757, 116, 4, 8, 110⟩,
  ⟨757, 128, 6, 6, 50⟩,
  ⟨757, 129, 6, 6, 82⟩,
  ⟨757, 132, 6, 6, 80⟩,
  ⟨757, 133, 6, 6, 102⟩,
  ⟨757, 144, 6, 6, 82⟩,
  ⟨757, 148, 6, 6, 102⟩,
  ⟨757, 160, 5, 8, 82⟩,
  ⟨757, 161, 4, 8, 100⟩,
  ⟨757, 164, 4, 8, 100⟩,
  ⟨757, 165, 4, 8, 110⟩,
  ⟨757, 176, 4, 8, 100⟩,
  ⟨757, 180, 4, 8, 110⟩,
  ⟨757, 192, 5, 8, 82⟩,
  ⟨757, 193, 4, 8, 100⟩,
  ⟨757, 196, 4, 8, 100⟩,
  ⟨757, 197, 4, 8, 110⟩,
  ⟨757, 208, 4, 8, 100⟩,
  ⟨757, 212, 4, 8, 110⟩,
  ⟨757, 224, 4, 10, 94⟩,
  ⟨757, 225, 4, 10, 104⟩,
  ⟨757, 228, 4, 10, 104⟩,
  ⟨757, 229, 4, 10, 108⟩,
  ⟨757, 240, 4, 10, 104⟩,
  ⟨757, 244, 4, 10, 108⟩,
  ⟨757, 512, 6, 6, 50⟩,
  ⟨757, 513, 6, 6, 82⟩,
  ⟨757, 516, 6, 6, 80⟩,
  ⟨757, 517, 6, 6, 102⟩,
  ⟨757, 528, 6, 6, 82⟩,
  ⟨757, 532, 6, 6, 102⟩,
  ⟨757, 544, 5, 8, 82⟩,
  ⟨757, 545, 4, 8, 100⟩,
  ⟨757, 548, 4, 8, 100⟩,
  ⟨757, 549, 4, 8, 110⟩,
  ⟨757, 560, 4, 8, 100⟩,
  ⟨757, 564, 4, 8, 110⟩,
  ⟨757, 576, 5, 8, 82⟩,
  ⟨757, 577, 4, 8, 100⟩,
  ⟨757, 580, 4, 8, 100⟩,
  ⟨757, 581, 4, 8, 110⟩,
  ⟨757, 592, 4, 8, 100⟩,
  ⟨757, 596, 4, 8, 110⟩,
  ⟨757, 608, 4, 10, 94⟩,
  ⟨757, 609, 4, 10, 104⟩,
  ⟨757, 612, 4, 10, 104⟩,
  ⟨757, 613, 4, 10, 108⟩,
  ⟨757, 624, 4, 10, 104⟩,
  ⟨757, 628, 4, 10, 108⟩,
  ⟨757, 640, 5, 8, 82⟩,
  ⟨757, 641, 4, 8, 100⟩,
  ⟨757, 644, 4, 8, 100⟩,
  ⟨757, 645, 4, 8, 110⟩,
  ⟨757, 656, 4, 8, 100⟩,
  ⟨757, 660, 4, 8, 110⟩,
  ⟨757, 672, 4, 10, 94⟩,
  ⟨757, 673, 4, 10, 104⟩,
  ⟨757, 676, 4, 10, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange757J0Keys : erdos1011PriceS10A7L5EdgeRange757J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange757J0Domain 757 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange757J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange757J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange757J0 {R J : Nat}
    (hR : 757 ≤ R ∧ R < 758) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 677)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange757J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange757J0Keys erdos1011PriceS10A7L5EdgeRange757J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange757J0
