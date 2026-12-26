import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1013J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1013J1Table : List Erdos1011PriceWitness := [
  ⟨1013, 656, 3, 6, 87⟩,
  ⟨1013, 657, 3, 6, 99⟩,
  ⟨1013, 660, 3, 6, 98⟩,
  ⟨1013, 672, 3, 8, 83⟩,
  ⟨1013, 673, 3, 8, 93⟩,
  ⟨1013, 676, 3, 8, 94⟩,
  ⟨1013, 704, 3, 8, 83⟩,
  ⟨1013, 708, 3, 8, 94⟩,
  ⟨1013, 720, 3, 8, 93⟩,
  ⟨1013, 768, 4, 6, 68⟩,
  ⟨1013, 769, 3, 6, 87⟩,
  ⟨1013, 772, 3, 6, 86⟩,
  ⟨1013, 773, 3, 6, 98⟩,
  ⟨1013, 784, 3, 6, 87⟩,
  ⟨1013, 785, 3, 6, 99⟩,
  ⟨1013, 788, 3, 6, 98⟩,
  ⟨1013, 800, 3, 8, 83⟩,
  ⟨1013, 801, 3, 8, 93⟩,
  ⟨1013, 804, 3, 8, 94⟩,
  ⟨1013, 832, 3, 8, 83⟩,
  ⟨1013, 836, 3, 8, 94⟩,
  ⟨1013, 848, 3, 8, 93⟩,
  ⟨1013, 896, 2, 8, 78⟩,
  ⟨1013, 897, 2, 8, 84⟩,
  ⟨1013, 900, 2, 8, 88⟩,
  ⟨1013, 912, 2, 8, 84⟩,
  ⟨1013, 928, 2, 8, 78⟩,
  ⟨1013, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range1013J1Keys : erdos1011PriceS10A4L7Range1013J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1013J1Domain 1013 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1013J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1013J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1013J1Keys erdos1011PriceS10A4L7Range1013J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1013J1
