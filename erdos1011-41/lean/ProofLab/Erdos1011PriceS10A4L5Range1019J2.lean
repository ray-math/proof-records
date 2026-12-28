import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1019J2Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (777 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1019J2Table : List Erdos1011PriceWitness := [
  ⟨1019, 777, 3, 6, 92⟩,
  ⟨1019, 778, 3, 6, 91⟩,
  ⟨1019, 784, 3, 6, 78⟩,
  ⟨1019, 786, 3, 6, 92⟩,
  ⟨1019, 800, 2, 6, 78⟩,
  ⟨1019, 801, 2, 8, 86⟩,
  ⟨1019, 802, 2, 6, 90⟩,
  ⟨1019, 808, 2, 6, 90⟩,
  ⟨1019, 816, 2, 8, 86⟩,
  ⟨1019, 832, 2, 6, 78⟩,
  ⟨1019, 833, 2, 8, 86⟩,
  ⟨1019, 834, 2, 6, 90⟩,
  ⟨1019, 840, 2, 6, 90⟩,
  ⟨1019, 848, 2, 8, 86⟩,
  ⟨1019, 864, 2, 8, 82⟩,
  ⟨1019, 896, 2, 6, 78⟩,
  ⟨1019, 897, 2, 8, 86⟩,
  ⟨1019, 898, 2, 6, 90⟩,
  ⟨1019, 904, 2, 6, 90⟩,
  ⟨1019, 912, 2, 8, 86⟩,
  ⟨1019, 928, 2, 8, 82⟩,
  ⟨1019, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L5Range1019J2Keys : erdos1011PriceS10A4L5Range1019J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1019J2Domain 1019 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1019J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1019J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1019J2 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 777 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1019J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1019J2Keys erdos1011PriceS10A4L5Range1019J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1019J2
