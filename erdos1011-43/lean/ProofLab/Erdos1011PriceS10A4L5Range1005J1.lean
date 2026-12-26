import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1005J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (456 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1005J1Table : List Erdos1011PriceWitness := [
  ⟨1005, 456, 3, 8, 93⟩,
  ⟨1005, 480, 2, 8, 80⟩,
  ⟨1005, 512, 4, 4, 42⟩,
  ⟨1005, 513, 4, 4, 66⟩,
  ⟨1005, 516, 4, 4, 68⟩,
  ⟨1005, 517, 4, 4, 86⟩,
  ⟨1005, 520, 4, 4, 68⟩,
  ⟨1005, 521, 4, 4, 86⟩,
  ⟨1005, 544, 4, 6, 68⟩,
  ⟨1005, 545, 4, 6, 86⟩,
  ⟨1005, 548, 4, 6, 88⟩,
  ⟨1005, 549, 3, 6, 100⟩,
  ⟨1005, 552, 4, 6, 88⟩,
  ⟨1005, 553, 3, 6, 100⟩,
  ⟨1005, 576, 4, 6, 68⟩,
  ⟨1005, 577, 4, 6, 86⟩,
  ⟨1005, 580, 4, 6, 88⟩,
  ⟨1005, 581, 3, 6, 100⟩,
  ⟨1005, 584, 4, 6, 88⟩,
  ⟨1005, 585, 3, 6, 100⟩,
  ⟨1005, 608, 3, 8, 83⟩,
  ⟨1005, 609, 3, 8, 94⟩,
  ⟨1005, 612, 3, 8, 93⟩,
  ⟨1005, 616, 3, 8, 93⟩,
  ⟨1005, 640, 4, 6, 68⟩,
  ⟨1005, 641, 4, 6, 86⟩,
  ⟨1005, 644, 4, 6, 88⟩,
  ⟨1005, 645, 3, 6, 100⟩,
  ⟨1005, 648, 4, 6, 88⟩,
  ⟨1005, 649, 3, 6, 100⟩,
  ⟨1005, 672, 3, 8, 83⟩,
  ⟨1005, 673, 3, 8, 94⟩,
  ⟨1005, 676, 3, 8, 93⟩,
  ⟨1005, 680, 3, 8, 93⟩,
  ⟨1005, 704, 3, 8, 83⟩,
  ⟨1005, 705, 3, 8, 94⟩,
  ⟨1005, 708, 3, 8, 93⟩,
  ⟨1005, 712, 3, 8, 93⟩,
  ⟨1005, 736, 2, 8, 80⟩,
  ⟨1005, 768, 4, 6, 68⟩,
  ⟨1005, 769, 4, 6, 86⟩,
  ⟨1005, 772, 4, 6, 88⟩,
  ⟨1005, 773, 3, 6, 100⟩,
  ⟨1005, 776, 4, 6, 88⟩,
  ⟨1005, 777, 3, 6, 100⟩,
  ⟨1005, 800, 3, 8, 83⟩,
  ⟨1005, 801, 3, 8, 94⟩,
  ⟨1005, 804, 3, 8, 93⟩,
  ⟨1005, 808, 3, 8, 93⟩,
  ⟨1005, 832, 3, 8, 83⟩,
  ⟨1005, 833, 3, 8, 94⟩,
  ⟨1005, 836, 3, 8, 93⟩,
  ⟨1005, 840, 3, 8, 93⟩,
  ⟨1005, 864, 2, 8, 80⟩,
  ⟨1005, 896, 3, 8, 83⟩,
  ⟨1005, 897, 3, 8, 94⟩,
  ⟨1005, 900, 3, 8, 93⟩,
  ⟨1005, 904, 3, 8, 93⟩,
  ⟨1005, 928, 2, 8, 80⟩,
  ⟨1005, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L5Range1005J1Keys : erdos1011PriceS10A4L5Range1005J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1005J1Domain 1005 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1005J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1005J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1005J1 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 456 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1005J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1005J1Keys erdos1011PriceS10A4L5Range1005J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1005J1
