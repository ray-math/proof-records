import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1003J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (456 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1003J1Table : List Erdos1011PriceWitness := [
  ⟨1003, 456, 3, 8, 94⟩,
  ⟨1003, 480, 2, 8, 80⟩,
  ⟨1003, 512, 4, 4, 42⟩,
  ⟨1003, 513, 4, 4, 68⟩,
  ⟨1003, 514, 4, 4, 68⟩,
  ⟨1003, 520, 4, 4, 66⟩,
  ⟨1003, 521, 4, 4, 86⟩,
  ⟨1003, 522, 4, 4, 86⟩,
  ⟨1003, 544, 4, 6, 68⟩,
  ⟨1003, 545, 4, 6, 88⟩,
  ⟨1003, 546, 4, 6, 88⟩,
  ⟨1003, 552, 4, 6, 86⟩,
  ⟨1003, 553, 3, 6, 100⟩,
  ⟨1003, 554, 3, 6, 100⟩,
  ⟨1003, 576, 4, 6, 68⟩,
  ⟨1003, 577, 4, 6, 88⟩,
  ⟨1003, 578, 4, 6, 88⟩,
  ⟨1003, 584, 4, 6, 86⟩,
  ⟨1003, 585, 3, 6, 100⟩,
  ⟨1003, 586, 3, 6, 100⟩,
  ⟨1003, 608, 3, 8, 83⟩,
  ⟨1003, 609, 3, 8, 93⟩,
  ⟨1003, 610, 3, 8, 93⟩,
  ⟨1003, 616, 3, 8, 94⟩,
  ⟨1003, 640, 4, 6, 68⟩,
  ⟨1003, 641, 4, 6, 88⟩,
  ⟨1003, 642, 4, 6, 88⟩,
  ⟨1003, 648, 4, 6, 86⟩,
  ⟨1003, 649, 3, 6, 100⟩,
  ⟨1003, 650, 3, 6, 100⟩,
  ⟨1003, 672, 3, 8, 83⟩,
  ⟨1003, 673, 3, 8, 93⟩,
  ⟨1003, 674, 3, 8, 93⟩,
  ⟨1003, 680, 3, 8, 94⟩,
  ⟨1003, 704, 3, 8, 83⟩,
  ⟨1003, 705, 3, 8, 93⟩,
  ⟨1003, 706, 3, 8, 93⟩,
  ⟨1003, 712, 3, 8, 94⟩,
  ⟨1003, 736, 2, 8, 80⟩,
  ⟨1003, 768, 4, 6, 68⟩,
  ⟨1003, 769, 4, 6, 88⟩,
  ⟨1003, 770, 4, 6, 88⟩,
  ⟨1003, 776, 4, 6, 86⟩,
  ⟨1003, 777, 3, 6, 100⟩,
  ⟨1003, 778, 3, 6, 100⟩,
  ⟨1003, 800, 3, 8, 83⟩,
  ⟨1003, 801, 3, 8, 93⟩,
  ⟨1003, 802, 3, 8, 93⟩,
  ⟨1003, 808, 3, 8, 94⟩,
  ⟨1003, 832, 3, 8, 83⟩,
  ⟨1003, 833, 3, 8, 93⟩,
  ⟨1003, 834, 3, 8, 93⟩,
  ⟨1003, 840, 3, 8, 94⟩,
  ⟨1003, 864, 2, 8, 80⟩,
  ⟨1003, 896, 3, 8, 83⟩,
  ⟨1003, 897, 3, 8, 93⟩,
  ⟨1003, 898, 3, 8, 93⟩,
  ⟨1003, 904, 3, 8, 94⟩,
  ⟨1003, 928, 2, 8, 80⟩,
  ⟨1003, 960, 2, 8, 80⟩]

theorem erdos1011PriceS10A4L5Range1003J1Keys : erdos1011PriceS10A4L5Range1003J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1003J1Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1003J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1003J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1003J1 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 456 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1003J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1003J1Keys erdos1011PriceS10A4L5Range1003J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1003J1
