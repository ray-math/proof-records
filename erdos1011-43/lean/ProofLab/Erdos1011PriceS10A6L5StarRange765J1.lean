import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange765J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (577 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange765J1Table : List Erdos1011PriceWitness := [
  ⟨765, 577, 4, 6, 90⟩,
  ⟨765, 580, 4, 6, 90⟩,
  ⟨765, 581, 4, 8, 106⟩,
  ⟨765, 584, 4, 8, 92⟩,
  ⟨765, 585, 4, 8, 106⟩,
  ⟨765, 592, 4, 8, 92⟩,
  ⟨765, 596, 4, 8, 106⟩,
  ⟨765, 608, 4, 8, 92⟩,
  ⟨765, 609, 3, 9, 106⟩,
  ⟨765, 612, 3, 9, 106⟩,
  ⟨765, 613, 3, 10, 116⟩,
  ⟨765, 616, 3, 10, 104⟩,
  ⟨765, 617, 3, 10, 112⟩,
  ⟨765, 624, 3, 10, 104⟩,
  ⟨765, 628, 3, 10, 112⟩,
  ⟨765, 640, 4, 6, 70⟩,
  ⟨765, 641, 4, 6, 90⟩,
  ⟨765, 644, 4, 6, 90⟩,
  ⟨765, 645, 4, 8, 106⟩,
  ⟨765, 648, 4, 8, 92⟩,
  ⟨765, 649, 4, 8, 106⟩,
  ⟨765, 656, 4, 8, 92⟩,
  ⟨765, 660, 4, 8, 106⟩,
  ⟨765, 672, 4, 8, 92⟩,
  ⟨765, 673, 3, 9, 106⟩,
  ⟨765, 676, 3, 9, 106⟩,
  ⟨765, 677, 3, 10, 116⟩,
  ⟨765, 680, 3, 10, 104⟩,
  ⟨765, 681, 3, 10, 112⟩,
  ⟨765, 688, 3, 10, 104⟩,
  ⟨765, 692, 3, 10, 112⟩,
  ⟨765, 704, 4, 8, 92⟩,
  ⟨765, 705, 3, 9, 106⟩,
  ⟨765, 708, 3, 9, 106⟩,
  ⟨765, 709, 3, 10, 116⟩,
  ⟨765, 712, 3, 10, 104⟩,
  ⟨765, 713, 3, 10, 112⟩,
  ⟨765, 720, 3, 10, 104⟩,
  ⟨765, 724, 3, 10, 112⟩,
  ⟨765, 736, 2, 10, 100⟩,
  ⟨765, 737, 2, 10, 104⟩,
  ⟨765, 740, 2, 10, 104⟩,
  ⟨765, 741, 0, 12, 104⟩,
  ⟨765, 744, 2, 12, 106⟩,
  ⟨765, 745, 0, 12, 104⟩,
  ⟨765, 752, 2, 12, 106⟩,
  ⟨765, 756, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange765J1Keys : erdos1011PriceS10A6L5StarRange765J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange765J1Domain 765 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange765J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange765J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange765J1 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 577 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange765J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange765J1Keys erdos1011PriceS10A6L5StarRange765J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange765J1
