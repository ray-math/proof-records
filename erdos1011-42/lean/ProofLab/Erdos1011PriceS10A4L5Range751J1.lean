import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range751J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (581 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range751J1Table : List Erdos1011PriceWitness := [
  ⟨751, 581, 3, 8, 102⟩,
  ⟨751, 584, 4, 6, 90⟩,
  ⟨751, 585, 4, 8, 104⟩,
  ⟨751, 586, 3, 8, 102⟩,
  ⟨751, 608, 3, 8, 90⟩,
  ⟨751, 609, 3, 8, 100⟩,
  ⟨751, 610, 3, 8, 94⟩,
  ⟨751, 612, 3, 8, 94⟩,
  ⟨751, 616, 3, 8, 100⟩,
  ⟨751, 640, 4, 6, 70⟩,
  ⟨751, 641, 4, 6, 90⟩,
  ⟨751, 642, 4, 8, 90⟩,
  ⟨751, 644, 4, 8, 90⟩,
  ⟨751, 645, 3, 8, 102⟩,
  ⟨751, 648, 4, 6, 90⟩,
  ⟨751, 649, 4, 8, 104⟩,
  ⟨751, 650, 3, 8, 102⟩,
  ⟨751, 672, 3, 8, 90⟩,
  ⟨751, 673, 3, 8, 100⟩,
  ⟨751, 674, 3, 8, 94⟩,
  ⟨751, 676, 3, 8, 94⟩,
  ⟨751, 680, 3, 8, 100⟩,
  ⟨751, 704, 3, 8, 90⟩,
  ⟨751, 705, 3, 8, 100⟩,
  ⟨751, 706, 3, 8, 94⟩,
  ⟨751, 708, 3, 8, 94⟩,
  ⟨751, 712, 3, 8, 100⟩,
  ⟨751, 736, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range751J1Keys : erdos1011PriceS10A4L5Range751J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range751J1Domain 751 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range751J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range751J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range751J1 {R J : Nat}
    (hR : 751 ≤ R ∧ R < 752) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 581 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range751J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range751J1Keys erdos1011PriceS10A4L5Range751J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range751J1
