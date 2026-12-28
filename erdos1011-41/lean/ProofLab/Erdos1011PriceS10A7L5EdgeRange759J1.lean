import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange759J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange759J1Table : List Erdos1011PriceWitness := [
  ⟨759, 577, 4, 8, 92⟩,
  ⟨759, 578, 4, 8, 92⟩,
  ⟨759, 580, 4, 6, 90⟩,
  ⟨759, 581, 4, 8, 106⟩,
  ⟨759, 592, 4, 6, 90⟩,
  ⟨759, 594, 4, 8, 106⟩,
  ⟨759, 596, 4, 8, 106⟩,
  ⟨759, 608, 4, 8, 92⟩,
  ⟨759, 609, 3, 10, 105⟩,
  ⟨759, 610, 3, 10, 105⟩,
  ⟨759, 612, 3, 9, 106⟩,
  ⟨759, 613, 3, 10, 114⟩,
  ⟨759, 624, 3, 9, 106⟩,
  ⟨759, 626, 3, 10, 114⟩,
  ⟨759, 628, 3, 10, 117⟩,
  ⟨759, 640, 4, 6, 70⟩,
  ⟨759, 641, 4, 8, 92⟩,
  ⟨759, 642, 4, 8, 92⟩,
  ⟨759, 644, 4, 6, 90⟩,
  ⟨759, 645, 4, 8, 106⟩,
  ⟨759, 656, 4, 6, 90⟩,
  ⟨759, 658, 4, 8, 106⟩,
  ⟨759, 660, 4, 8, 106⟩,
  ⟨759, 672, 4, 8, 92⟩,
  ⟨759, 673, 3, 10, 105⟩,
  ⟨759, 674, 3, 10, 105⟩,
  ⟨759, 676, 3, 9, 106⟩,
  ⟨759, 677, 3, 10, 114⟩,
  ⟨759, 688, 3, 9, 106⟩,
  ⟨759, 690, 3, 10, 114⟩,
  ⟨759, 692, 3, 10, 117⟩,
  ⟨759, 704, 4, 8, 92⟩,
  ⟨759, 705, 3, 10, 105⟩,
  ⟨759, 706, 3, 10, 105⟩,
  ⟨759, 708, 3, 9, 106⟩,
  ⟨759, 709, 3, 10, 114⟩,
  ⟨759, 720, 3, 9, 106⟩,
  ⟨759, 722, 3, 10, 114⟩,
  ⟨759, 724, 3, 10, 117⟩,
  ⟨759, 736, 2, 10, 104⟩,
  ⟨759, 737, 2, 12, 108⟩,
  ⟨759, 738, 2, 12, 108⟩,
  ⟨759, 740, 2, 12, 110⟩,
  ⟨759, 741, 1, 12, 112⟩,
  ⟨759, 752, 2, 12, 110⟩,
  ⟨759, 754, 1, 12, 112⟩,
  ⟨759, 756, 0, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange759J1Keys : erdos1011PriceS10A7L5EdgeRange759J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange759J1Domain 759 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange759J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange759J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange759J1 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange759J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange759J1Keys erdos1011PriceS10A7L5EdgeRange759J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange759J1
