import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range999J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (549 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range999J1Table : List Erdos1011PriceWitness := [
  ⟨999, 549, 3, 6, 86⟩,
  ⟨999, 576, 3, 5, 58⟩,
  ⟨999, 577, 3, 6, 74⟩,
  ⟨999, 578, 3, 6, 75⟩,
  ⟨999, 580, 3, 6, 74⟩,
  ⟨999, 581, 3, 6, 86⟩,
  ⟨999, 608, 3, 6, 75⟩,
  ⟨999, 609, 3, 8, 87⟩,
  ⟨999, 610, 3, 8, 86⟩,
  ⟨999, 612, 3, 8, 87⟩,
  ⟨999, 640, 3, 5, 58⟩,
  ⟨999, 641, 3, 6, 74⟩,
  ⟨999, 642, 3, 6, 75⟩,
  ⟨999, 644, 3, 6, 74⟩,
  ⟨999, 645, 3, 6, 86⟩,
  ⟨999, 672, 3, 6, 75⟩,
  ⟨999, 673, 3, 8, 87⟩,
  ⟨999, 674, 3, 8, 86⟩,
  ⟨999, 676, 3, 8, 87⟩,
  ⟨999, 704, 3, 6, 75⟩,
  ⟨999, 705, 3, 8, 87⟩,
  ⟨999, 706, 3, 8, 86⟩,
  ⟨999, 708, 3, 8, 87⟩,
  ⟨999, 736, 2, 8, 84⟩,
  ⟨999, 768, 3, 5, 58⟩,
  ⟨999, 769, 3, 6, 74⟩,
  ⟨999, 770, 3, 6, 75⟩,
  ⟨999, 772, 3, 6, 74⟩,
  ⟨999, 773, 3, 6, 86⟩,
  ⟨999, 800, 3, 6, 75⟩,
  ⟨999, 801, 3, 8, 87⟩,
  ⟨999, 802, 3, 8, 86⟩,
  ⟨999, 804, 3, 8, 87⟩,
  ⟨999, 832, 3, 6, 75⟩,
  ⟨999, 833, 3, 8, 87⟩,
  ⟨999, 834, 3, 8, 86⟩,
  ⟨999, 836, 3, 8, 87⟩,
  ⟨999, 864, 2, 8, 84⟩,
  ⟨999, 896, 3, 6, 75⟩,
  ⟨999, 897, 3, 8, 87⟩,
  ⟨999, 898, 3, 8, 86⟩,
  ⟨999, 900, 3, 8, 87⟩,
  ⟨999, 928, 2, 8, 84⟩,
  ⟨999, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range999J1Keys : erdos1011PriceS10A4L5Range999J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range999J1Domain 999 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range999J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range999J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range999J1 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 549 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range999J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range999J1Keys erdos1011PriceS10A4L5Range999J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range999J1
