import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1003J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (649 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1003J1Table : List Erdos1011PriceWitness := [
  ⟨1003, 649, 3, 8, 94⟩,
  ⟨1003, 650, 3, 6, 98⟩,
  ⟨1003, 672, 3, 6, 87⟩,
  ⟨1003, 673, 3, 8, 93⟩,
  ⟨1003, 674, 3, 6, 99⟩,
  ⟨1003, 680, 3, 6, 98⟩,
  ⟨1003, 704, 3, 8, 83⟩,
  ⟨1003, 706, 3, 8, 93⟩,
  ⟨1003, 712, 3, 8, 94⟩,
  ⟨1003, 768, 4, 6, 68⟩,
  ⟨1003, 769, 3, 8, 83⟩,
  ⟨1003, 770, 3, 6, 87⟩,
  ⟨1003, 776, 3, 6, 86⟩,
  ⟨1003, 777, 3, 8, 94⟩,
  ⟨1003, 778, 3, 6, 98⟩,
  ⟨1003, 800, 3, 6, 87⟩,
  ⟨1003, 801, 3, 8, 93⟩,
  ⟨1003, 802, 3, 6, 99⟩,
  ⟨1003, 808, 3, 6, 98⟩,
  ⟨1003, 832, 3, 8, 83⟩,
  ⟨1003, 834, 3, 8, 93⟩,
  ⟨1003, 840, 3, 8, 94⟩,
  ⟨1003, 896, 2, 8, 78⟩,
  ⟨1003, 897, 2, 8, 78⟩,
  ⟨1003, 898, 2, 8, 84⟩,
  ⟨1003, 904, 2, 8, 88⟩,
  ⟨1003, 928, 2, 8, 84⟩,
  ⟨1003, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L7Range1003J1Keys : erdos1011PriceS10A4L7Range1003J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1003J1Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1003J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1003J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1003J1 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 649 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1003J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1003J1Keys erdos1011PriceS10A4L7Range1003J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1003J1
