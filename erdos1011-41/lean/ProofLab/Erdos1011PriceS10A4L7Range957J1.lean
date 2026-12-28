import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range957J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (648 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range957J1Table : List Erdos1011PriceWitness := [
  ⟨957, 648, 3, 8, 83⟩,
  ⟨957, 649, 3, 8, 94⟩,
  ⟨957, 656, 3, 8, 83⟩,
  ⟨957, 657, 3, 8, 94⟩,
  ⟨957, 660, 3, 8, 93⟩,
  ⟨957, 672, 3, 6, 87⟩,
  ⟨957, 673, 3, 6, 98⟩,
  ⟨957, 676, 3, 6, 99⟩,
  ⟨957, 680, 3, 8, 93⟩,
  ⟨957, 768, 4, 6, 68⟩,
  ⟨957, 769, 3, 6, 86⟩,
  ⟨957, 772, 3, 6, 87⟩,
  ⟨957, 773, 3, 6, 98⟩,
  ⟨957, 776, 3, 8, 83⟩,
  ⟨957, 777, 3, 8, 94⟩,
  ⟨957, 784, 3, 8, 83⟩,
  ⟨957, 785, 3, 8, 94⟩,
  ⟨957, 788, 3, 8, 93⟩,
  ⟨957, 800, 3, 6, 87⟩,
  ⟨957, 801, 3, 6, 98⟩,
  ⟨957, 804, 3, 6, 99⟩,
  ⟨957, 808, 3, 8, 93⟩,
  ⟨957, 896, 2, 8, 78⟩,
  ⟨957, 897, 2, 8, 88⟩,
  ⟨957, 900, 2, 8, 84⟩,
  ⟨957, 904, 2, 8, 78⟩,
  ⟨957, 912, 2, 8, 78⟩,
  ⟨957, 928, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range957J1Keys : erdos1011PriceS10A4L7Range957J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range957J1Domain 957 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range957J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range957J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range957J1 {R J : Nat}
    (hR : 957 ≤ R ∧ R < 958) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 648 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range957J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range957J1Keys erdos1011PriceS10A4L7Range957J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range957J1
