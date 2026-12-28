import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1011J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (786 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1011J1Table : List Erdos1011PriceWitness := [
  ⟨1011, 786, 3, 6, 86⟩,
  ⟨1011, 800, 3, 6, 75⟩,
  ⟨1011, 801, 3, 8, 86⟩,
  ⟨1011, 802, 3, 8, 87⟩,
  ⟨1011, 832, 3, 6, 75⟩,
  ⟨1011, 834, 3, 8, 87⟩,
  ⟨1011, 848, 3, 8, 87⟩,
  ⟨1011, 896, 3, 6, 75⟩,
  ⟨1011, 897, 2, 8, 82⟩,
  ⟨1011, 898, 2, 8, 86⟩,
  ⟨1011, 912, 2, 8, 86⟩,
  ⟨1011, 928, 2, 8, 82⟩,
  ⟨1011, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range1011J1Keys : erdos1011PriceS10A4L7Range1011J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1011J1Domain 1011 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1011J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1011J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1011J1 {R J : Nat}
    (hR : 1011 ≤ R ∧ R < 1012) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 786 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1011J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1011J1Keys erdos1011PriceS10A4L7Range1011J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1011J1
