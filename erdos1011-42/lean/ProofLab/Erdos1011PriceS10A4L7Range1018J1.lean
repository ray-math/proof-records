import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1018J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (656 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1018J1Table : List Erdos1011PriceWitness := [
  ⟨1018, 656, 3, 8, 83⟩,
  ⟨1018, 658, 3, 8, 94⟩,
  ⟨1018, 672, 3, 8, 83⟩,
  ⟨1018, 674, 3, 8, 94⟩,
  ⟨1018, 680, 3, 8, 93⟩,
  ⟨1018, 704, 3, 6, 87⟩,
  ⟨1018, 706, 3, 6, 98⟩,
  ⟨1018, 712, 3, 6, 99⟩,
  ⟨1018, 720, 3, 8, 93⟩,
  ⟨1018, 768, 4, 6, 68⟩,
  ⟨1018, 770, 3, 6, 86⟩,
  ⟨1018, 776, 3, 6, 87⟩,
  ⟨1018, 778, 3, 6, 98⟩,
  ⟨1018, 784, 3, 8, 83⟩,
  ⟨1018, 786, 3, 8, 94⟩,
  ⟨1018, 800, 3, 8, 83⟩,
  ⟨1018, 802, 3, 8, 94⟩,
  ⟨1018, 808, 3, 8, 93⟩,
  ⟨1018, 832, 3, 6, 87⟩,
  ⟨1018, 834, 3, 6, 98⟩,
  ⟨1018, 840, 3, 6, 99⟩,
  ⟨1018, 848, 3, 8, 93⟩,
  ⟨1018, 896, 2, 8, 78⟩,
  ⟨1018, 898, 2, 8, 88⟩,
  ⟨1018, 904, 2, 8, 84⟩,
  ⟨1018, 912, 2, 8, 78⟩,
  ⟨1018, 928, 2, 8, 78⟩,
  ⟨1018, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range1018J1Keys : erdos1011PriceS10A4L7Range1018J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1018J1Domain 1018 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1018J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1018J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1018J1 {R J : Nat}
    (hR : 1018 ≤ R ∧ R < 1019) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 656 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1018J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1018J1Keys erdos1011PriceS10A4L7Range1018J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1018J1
