import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange766J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (578 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange766J1Table : List Erdos1011PriceWitness := [
  ⟨766, 578, 4, 6, 90⟩,
  ⟨766, 580, 4, 8, 92⟩,
  ⟨766, 584, 4, 8, 92⟩,
  ⟨766, 586, 4, 8, 106⟩,
  ⟨766, 592, 4, 6, 90⟩,
  ⟨766, 594, 4, 8, 106⟩,
  ⟨766, 596, 4, 8, 106⟩,
  ⟨766, 608, 4, 8, 92⟩,
  ⟨766, 610, 3, 9, 106⟩,
  ⟨766, 612, 3, 10, 104⟩,
  ⟨766, 616, 3, 10, 104⟩,
  ⟨766, 618, 3, 10, 112⟩,
  ⟨766, 624, 3, 9, 106⟩,
  ⟨766, 626, 3, 10, 116⟩,
  ⟨766, 628, 3, 10, 112⟩,
  ⟨766, 640, 4, 6, 70⟩,
  ⟨766, 642, 4, 6, 90⟩,
  ⟨766, 644, 4, 8, 92⟩,
  ⟨766, 648, 4, 8, 92⟩,
  ⟨766, 650, 4, 8, 106⟩,
  ⟨766, 656, 4, 6, 90⟩,
  ⟨766, 658, 4, 8, 106⟩,
  ⟨766, 660, 4, 8, 106⟩,
  ⟨766, 672, 4, 8, 92⟩,
  ⟨766, 674, 3, 9, 106⟩,
  ⟨766, 676, 3, 10, 104⟩,
  ⟨766, 680, 3, 10, 104⟩,
  ⟨766, 682, 3, 10, 112⟩,
  ⟨766, 688, 3, 9, 106⟩,
  ⟨766, 690, 3, 10, 116⟩,
  ⟨766, 692, 3, 10, 112⟩,
  ⟨766, 704, 4, 8, 92⟩,
  ⟨766, 706, 3, 9, 106⟩,
  ⟨766, 708, 3, 10, 104⟩,
  ⟨766, 712, 3, 10, 104⟩,
  ⟨766, 714, 3, 10, 112⟩,
  ⟨766, 720, 3, 9, 106⟩,
  ⟨766, 722, 3, 10, 116⟩,
  ⟨766, 724, 3, 10, 112⟩,
  ⟨766, 736, 2, 10, 100⟩,
  ⟨766, 738, 2, 10, 104⟩,
  ⟨766, 740, 2, 12, 106⟩,
  ⟨766, 744, 2, 12, 106⟩,
  ⟨766, 746, 0, 12, 104⟩,
  ⟨766, 752, 2, 10, 104⟩,
  ⟨766, 754, 0, 12, 104⟩,
  ⟨766, 756, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange766J1Keys : erdos1011PriceS10A6L5StarRange766J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange766J1Domain 766 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange766J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange766J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange766J1 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 578 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange766J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange766J1Keys erdos1011PriceS10A6L5StarRange766J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange766J1
