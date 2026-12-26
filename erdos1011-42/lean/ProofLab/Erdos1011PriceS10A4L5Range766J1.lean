import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range766J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (586 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range766J1Table : List Erdos1011PriceWitness := [
  ⟨766, 586, 3, 8, 102⟩,
  ⟨766, 592, 4, 6, 90⟩,
  ⟨766, 594, 4, 8, 104⟩,
  ⟨766, 596, 3, 8, 102⟩,
  ⟨766, 608, 3, 8, 90⟩,
  ⟨766, 610, 3, 8, 100⟩,
  ⟨766, 612, 3, 8, 94⟩,
  ⟨766, 616, 3, 8, 94⟩,
  ⟨766, 624, 3, 8, 100⟩,
  ⟨766, 640, 4, 6, 70⟩,
  ⟨766, 642, 4, 6, 90⟩,
  ⟨766, 644, 4, 8, 90⟩,
  ⟨766, 648, 4, 8, 90⟩,
  ⟨766, 650, 3, 8, 102⟩,
  ⟨766, 656, 4, 6, 90⟩,
  ⟨766, 658, 4, 8, 104⟩,
  ⟨766, 660, 3, 8, 102⟩,
  ⟨766, 672, 3, 8, 90⟩,
  ⟨766, 674, 3, 8, 100⟩,
  ⟨766, 676, 3, 8, 94⟩,
  ⟨766, 680, 3, 8, 94⟩,
  ⟨766, 688, 3, 8, 100⟩,
  ⟨766, 704, 3, 8, 90⟩,
  ⟨766, 706, 3, 8, 100⟩,
  ⟨766, 708, 3, 8, 94⟩,
  ⟨766, 712, 3, 8, 94⟩,
  ⟨766, 720, 3, 8, 100⟩,
  ⟨766, 736, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range766J1Keys : erdos1011PriceS10A4L5Range766J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range766J1Domain 766 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range766J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range766J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range766J1 {R J : Nat}
    (hR : 766 ≤ R ∧ R < 767) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 586 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range766J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range766J1Keys erdos1011PriceS10A4L5Range766J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range766J1
