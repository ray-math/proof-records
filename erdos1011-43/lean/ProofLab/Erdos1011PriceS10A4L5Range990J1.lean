import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range990J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (650 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range990J1Table : List Erdos1011PriceWitness := [
  ⟨990, 650, 3, 8, 102⟩,
  ⟨990, 656, 4, 6, 90⟩,
  ⟨990, 658, 4, 8, 104⟩,
  ⟨990, 660, 3, 8, 102⟩,
  ⟨990, 704, 3, 8, 90⟩,
  ⟨990, 706, 3, 8, 100⟩,
  ⟨990, 708, 3, 8, 94⟩,
  ⟨990, 712, 3, 8, 94⟩,
  ⟨990, 720, 3, 8, 100⟩,
  ⟨990, 768, 4, 6, 70⟩,
  ⟨990, 770, 4, 6, 90⟩,
  ⟨990, 772, 4, 8, 90⟩,
  ⟨990, 776, 4, 8, 90⟩,
  ⟨990, 778, 3, 8, 102⟩,
  ⟨990, 784, 4, 6, 90⟩,
  ⟨990, 786, 4, 8, 104⟩,
  ⟨990, 788, 3, 8, 102⟩,
  ⟨990, 832, 3, 8, 90⟩,
  ⟨990, 834, 3, 8, 100⟩,
  ⟨990, 836, 3, 8, 94⟩,
  ⟨990, 840, 3, 8, 94⟩,
  ⟨990, 848, 3, 8, 100⟩,
  ⟨990, 896, 3, 8, 90⟩,
  ⟨990, 898, 3, 8, 100⟩,
  ⟨990, 900, 3, 8, 94⟩,
  ⟨990, 904, 3, 8, 94⟩,
  ⟨990, 912, 3, 8, 100⟩,
  ⟨990, 960, 2, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range990J1Keys : erdos1011PriceS10A4L5Range990J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range990J1Domain 990 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range990J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range990J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range990J1 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 650 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range990J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range990J1Keys erdos1011PriceS10A4L5Range990J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range990J1
