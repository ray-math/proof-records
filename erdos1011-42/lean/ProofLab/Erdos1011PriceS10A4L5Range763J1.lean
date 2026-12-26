import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range763J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (585 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range763J1Table : List Erdos1011PriceWitness := [
  ⟨763, 585, 3, 8, 102⟩,
  ⟨763, 586, 4, 8, 104⟩,
  ⟨763, 592, 4, 8, 90⟩,
  ⟨763, 594, 3, 8, 102⟩,
  ⟨763, 608, 3, 8, 90⟩,
  ⟨763, 609, 3, 8, 94⟩,
  ⟨763, 610, 3, 8, 100⟩,
  ⟨763, 616, 3, 8, 100⟩,
  ⟨763, 624, 3, 8, 94⟩,
  ⟨763, 640, 4, 6, 70⟩,
  ⟨763, 641, 4, 8, 90⟩,
  ⟨763, 642, 4, 6, 90⟩,
  ⟨763, 648, 4, 6, 90⟩,
  ⟨763, 649, 3, 8, 102⟩,
  ⟨763, 650, 4, 8, 104⟩,
  ⟨763, 656, 4, 8, 90⟩,
  ⟨763, 658, 3, 8, 102⟩,
  ⟨763, 672, 3, 8, 90⟩,
  ⟨763, 673, 3, 8, 94⟩,
  ⟨763, 674, 3, 8, 100⟩,
  ⟨763, 680, 3, 8, 100⟩,
  ⟨763, 688, 3, 8, 94⟩,
  ⟨763, 704, 3, 8, 90⟩,
  ⟨763, 705, 3, 8, 94⟩,
  ⟨763, 706, 3, 8, 100⟩,
  ⟨763, 712, 3, 8, 100⟩,
  ⟨763, 720, 3, 8, 94⟩,
  ⟨763, 736, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range763J1Keys : erdos1011PriceS10A4L5Range763J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range763J1Domain 763 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range763J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range763J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range763J1 {R J : Nat}
    (hR : 763 ≤ R ∧ R < 764) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 585 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range763J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range763J1Keys erdos1011PriceS10A4L5Range763J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range763J1
