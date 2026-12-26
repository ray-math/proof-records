import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1022J2Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (778 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1022J2Table : List Erdos1011PriceWitness := [
  ⟨1022, 778, 3, 6, 92⟩,
  ⟨1022, 784, 3, 5, 76⟩,
  ⟨1022, 786, 3, 6, 91⟩,
  ⟨1022, 788, 3, 6, 92⟩,
  ⟨1022, 800, 2, 6, 78⟩,
  ⟨1022, 802, 2, 6, 90⟩,
  ⟨1022, 804, 2, 8, 86⟩,
  ⟨1022, 808, 2, 8, 86⟩,
  ⟨1022, 816, 2, 6, 90⟩,
  ⟨1022, 832, 2, 6, 78⟩,
  ⟨1022, 834, 2, 6, 90⟩,
  ⟨1022, 836, 2, 8, 86⟩,
  ⟨1022, 840, 2, 8, 86⟩,
  ⟨1022, 848, 2, 6, 90⟩,
  ⟨1022, 864, 2, 8, 82⟩,
  ⟨1022, 896, 2, 6, 78⟩,
  ⟨1022, 898, 2, 6, 90⟩,
  ⟨1022, 900, 2, 8, 86⟩,
  ⟨1022, 904, 2, 8, 86⟩,
  ⟨1022, 912, 2, 6, 90⟩,
  ⟨1022, 928, 2, 8, 82⟩,
  ⟨1022, 960, 2, 8, 82⟩]

theorem erdos1011PriceS10A4L5Range1022J2Keys : erdos1011PriceS10A4L5Range1022J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1022J2Domain 1022 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1022J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1022J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1022J2 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 778 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1022J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1022J2Keys erdos1011PriceS10A4L5Range1022J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1022J2
