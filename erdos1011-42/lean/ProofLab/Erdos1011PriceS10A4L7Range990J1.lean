import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range990J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (650 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range990J1Table : List Erdos1011PriceWitness := [
  ⟨990, 650, 3, 8, 93⟩,
  ⟨990, 656, 3, 6, 87⟩,
  ⟨990, 658, 3, 6, 99⟩,
  ⟨990, 660, 3, 8, 93⟩,
  ⟨990, 704, 3, 6, 86⟩,
  ⟨990, 706, 3, 6, 98⟩,
  ⟨990, 708, 3, 8, 94⟩,
  ⟨990, 712, 3, 8, 94⟩,
  ⟨990, 720, 3, 6, 98⟩,
  ⟨990, 768, 4, 6, 68⟩,
  ⟨990, 770, 3, 6, 87⟩,
  ⟨990, 772, 3, 8, 83⟩,
  ⟨990, 776, 3, 8, 83⟩,
  ⟨990, 778, 3, 8, 93⟩,
  ⟨990, 784, 3, 6, 87⟩,
  ⟨990, 786, 3, 6, 99⟩,
  ⟨990, 788, 3, 8, 93⟩,
  ⟨990, 832, 3, 6, 86⟩,
  ⟨990, 834, 3, 6, 98⟩,
  ⟨990, 836, 3, 8, 94⟩,
  ⟨990, 840, 3, 8, 94⟩,
  ⟨990, 848, 3, 6, 98⟩,
  ⟨990, 896, 2, 8, 78⟩,
  ⟨990, 898, 2, 8, 84⟩,
  ⟨990, 900, 2, 8, 78⟩,
  ⟨990, 904, 2, 8, 78⟩,
  ⟨990, 912, 2, 8, 84⟩,
  ⟨990, 960, 2, 8, 88⟩]

theorem erdos1011PriceS10A4L7Range990J1Keys : erdos1011PriceS10A4L7Range990J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range990J1Domain 990 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range990J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range990J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range990J1 {R J : Nat}
    (hR : 990 ≤ R ∧ R < 991) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 650 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range990J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range990J1Keys erdos1011PriceS10A4L7Range990J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range990J1
