import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range891J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (585 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range891J1Table : List Erdos1011PriceWitness := [
  ⟨891, 585, 3, 8, 102⟩,
  ⟨891, 586, 4, 8, 104⟩,
  ⟨891, 592, 4, 8, 90⟩,
  ⟨891, 594, 3, 8, 102⟩,
  ⟨891, 608, 3, 8, 90⟩,
  ⟨891, 609, 3, 8, 94⟩,
  ⟨891, 610, 3, 8, 100⟩,
  ⟨891, 616, 3, 8, 100⟩,
  ⟨891, 624, 3, 8, 94⟩,
  ⟨891, 768, 4, 6, 70⟩,
  ⟨891, 769, 4, 8, 90⟩,
  ⟨891, 770, 4, 6, 90⟩,
  ⟨891, 776, 4, 6, 90⟩,
  ⟨891, 777, 3, 8, 102⟩,
  ⟨891, 778, 4, 8, 104⟩,
  ⟨891, 784, 4, 8, 90⟩,
  ⟨891, 786, 3, 8, 102⟩,
  ⟨891, 800, 3, 8, 90⟩,
  ⟨891, 801, 3, 8, 94⟩,
  ⟨891, 802, 3, 8, 100⟩,
  ⟨891, 808, 3, 8, 100⟩,
  ⟨891, 816, 3, 8, 94⟩,
  ⟨891, 832, 3, 8, 90⟩,
  ⟨891, 833, 3, 8, 94⟩,
  ⟨891, 834, 3, 8, 100⟩,
  ⟨891, 840, 3, 8, 100⟩,
  ⟨891, 848, 3, 8, 94⟩,
  ⟨891, 864, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range891J1Keys : erdos1011PriceS10A4L5Range891J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range891J1Domain 891 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range891J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range891J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range891J1 {R J : Nat}
    (hR : 891 ≤ R ∧ R < 892) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 585 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range891J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range891J1Keys erdos1011PriceS10A4L5Range891J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range891J1
