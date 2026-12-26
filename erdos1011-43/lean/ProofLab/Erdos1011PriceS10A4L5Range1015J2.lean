import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1015J2Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (773 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1015J2Table : List Erdos1011PriceWitness := [
  ⟨1015, 773, 3, 6, 92⟩,
  ⟨1015, 784, 3, 5, 76⟩,
  ⟨1015, 786, 3, 6, 92⟩,
  ⟨1015, 788, 3, 6, 91⟩,
  ⟨1015, 800, 2, 6, 78⟩,
  ⟨1015, 801, 2, 8, 86⟩,
  ⟨1015, 802, 2, 8, 86⟩,
  ⟨1015, 804, 2, 6, 90⟩,
  ⟨1015, 816, 2, 6, 90⟩,
  ⟨1015, 832, 2, 6, 78⟩,
  ⟨1015, 833, 2, 8, 86⟩,
  ⟨1015, 834, 2, 8, 86⟩,
  ⟨1015, 836, 2, 6, 90⟩,
  ⟨1015, 848, 2, 6, 90⟩,
  ⟨1015, 864, 2, 8, 82⟩,
  ⟨1015, 896, 2, 6, 78⟩,
  ⟨1015, 897, 2, 8, 86⟩,
  ⟨1015, 898, 2, 8, 86⟩,
  ⟨1015, 900, 2, 6, 90⟩,
  ⟨1015, 912, 2, 6, 90⟩,
  ⟨1015, 928, 2, 8, 82⟩,
  ⟨1015, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L5Range1015J2Keys : erdos1011PriceS10A4L5Range1015J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1015J2Domain 1015 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1015J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1015J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1015J2 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 773 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1015J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1015J2Keys erdos1011PriceS10A4L5Range1015J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1015J2
