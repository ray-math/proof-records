import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range759J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (581 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range759J1Table : List Erdos1011PriceWitness := [
  ⟨759, 581, 3, 8, 102⟩,
  ⟨759, 592, 4, 6, 90⟩,
  ⟨759, 594, 3, 8, 102⟩,
  ⟨759, 596, 4, 8, 104⟩,
  ⟨759, 608, 3, 8, 90⟩,
  ⟨759, 609, 3, 8, 94⟩,
  ⟨759, 610, 3, 8, 94⟩,
  ⟨759, 612, 3, 8, 100⟩,
  ⟨759, 624, 3, 8, 100⟩,
  ⟨759, 640, 4, 6, 70⟩,
  ⟨759, 641, 4, 8, 90⟩,
  ⟨759, 642, 4, 8, 90⟩,
  ⟨759, 644, 4, 6, 90⟩,
  ⟨759, 645, 3, 8, 102⟩,
  ⟨759, 656, 4, 6, 90⟩,
  ⟨759, 658, 3, 8, 102⟩,
  ⟨759, 660, 4, 8, 104⟩,
  ⟨759, 672, 3, 8, 90⟩,
  ⟨759, 673, 3, 8, 94⟩,
  ⟨759, 674, 3, 8, 94⟩,
  ⟨759, 676, 3, 8, 100⟩,
  ⟨759, 688, 3, 8, 100⟩,
  ⟨759, 704, 3, 8, 90⟩,
  ⟨759, 705, 3, 8, 94⟩,
  ⟨759, 706, 3, 8, 94⟩,
  ⟨759, 708, 3, 8, 100⟩,
  ⟨759, 720, 3, 8, 100⟩,
  ⟨759, 736, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range759J1Keys : erdos1011PriceS10A4L5Range759J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range759J1Domain 759 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range759J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range759J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range759J1 {R J : Nat}
    (hR : 759 ≤ R ∧ R < 760) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 581 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range759J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range759J1Keys erdos1011PriceS10A4L5Range759J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range759J1
