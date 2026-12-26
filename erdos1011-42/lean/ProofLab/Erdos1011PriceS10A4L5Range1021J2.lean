import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1021J2Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (776 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1021J2Table : List Erdos1011PriceWitness := [
  ⟨1021, 776, 3, 6, 78⟩,
  ⟨1021, 777, 3, 6, 92⟩,
  ⟨1021, 784, 3, 6, 78⟩,
  ⟨1021, 788, 3, 6, 92⟩,
  ⟨1021, 800, 2, 6, 78⟩,
  ⟨1021, 801, 2, 6, 90⟩,
  ⟨1021, 804, 2, 6, 90⟩,
  ⟨1021, 808, 2, 8, 86⟩,
  ⟨1021, 816, 2, 8, 86⟩,
  ⟨1021, 832, 2, 6, 78⟩,
  ⟨1021, 833, 2, 6, 90⟩,
  ⟨1021, 836, 2, 6, 90⟩,
  ⟨1021, 840, 2, 8, 86⟩,
  ⟨1021, 848, 2, 8, 86⟩,
  ⟨1021, 864, 2, 8, 82⟩,
  ⟨1021, 896, 2, 6, 78⟩,
  ⟨1021, 897, 2, 6, 90⟩,
  ⟨1021, 900, 2, 6, 90⟩,
  ⟨1021, 904, 2, 8, 86⟩,
  ⟨1021, 912, 2, 8, 86⟩,
  ⟨1021, 928, 2, 8, 82⟩,
  ⟨1021, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L5Range1021J2Keys : erdos1011PriceS10A4L5Range1021J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1021J2Domain 1021 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1021J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1021J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1021J2 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 776 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1021J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1021J2Keys erdos1011PriceS10A4L5Range1021J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1021J2
