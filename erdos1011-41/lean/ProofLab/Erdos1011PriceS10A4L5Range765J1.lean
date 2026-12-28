import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range765J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (584 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range765J1Table : List Erdos1011PriceWitness := [
  ⟨765, 584, 4, 8, 90⟩,
  ⟨765, 585, 3, 8, 102⟩,
  ⟨765, 592, 4, 8, 90⟩,
  ⟨765, 596, 3, 8, 102⟩,
  ⟨765, 608, 3, 8, 90⟩,
  ⟨765, 609, 3, 8, 100⟩,
  ⟨765, 612, 3, 8, 100⟩,
  ⟨765, 616, 3, 8, 94⟩,
  ⟨765, 624, 3, 8, 94⟩,
  ⟨765, 640, 4, 6, 70⟩,
  ⟨765, 641, 4, 6, 90⟩,
  ⟨765, 644, 4, 6, 90⟩,
  ⟨765, 645, 4, 8, 104⟩,
  ⟨765, 648, 4, 8, 90⟩,
  ⟨765, 649, 3, 8, 102⟩,
  ⟨765, 656, 4, 8, 90⟩,
  ⟨765, 660, 3, 8, 102⟩,
  ⟨765, 672, 3, 8, 90⟩,
  ⟨765, 673, 3, 8, 100⟩,
  ⟨765, 676, 3, 8, 100⟩,
  ⟨765, 680, 3, 8, 94⟩,
  ⟨765, 688, 3, 8, 94⟩,
  ⟨765, 704, 3, 8, 90⟩,
  ⟨765, 705, 3, 8, 100⟩,
  ⟨765, 708, 3, 8, 100⟩,
  ⟨765, 712, 3, 8, 94⟩,
  ⟨765, 720, 3, 8, 94⟩,
  ⟨765, 736, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range765J1Keys : erdos1011PriceS10A4L5Range765J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range765J1Domain 765 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range765J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range765J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range765J1 {R J : Nat}
    (hR : 765 ≤ R ∧ R < 766) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 584 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range765J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range765J1Keys erdos1011PriceS10A4L5Range765J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range765J1
