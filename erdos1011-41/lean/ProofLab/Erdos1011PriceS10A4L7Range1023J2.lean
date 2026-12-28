import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1023J2Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (769 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1023J2Table : List Erdos1011PriceWitness := [
  ⟨1023, 769, 2, 6, 60⟩,
  ⟨1023, 770, 2, 6, 60⟩,
  ⟨1023, 772, 2, 6, 60⟩,
  ⟨1023, 773, 2, 6, 74⟩,
  ⟨1023, 776, 2, 6, 60⟩,
  ⟨1023, 777, 2, 6, 74⟩,
  ⟨1023, 778, 2, 6, 74⟩,
  ⟨1023, 784, 2, 6, 60⟩,
  ⟨1023, 785, 2, 6, 74⟩,
  ⟨1023, 786, 2, 6, 74⟩,
  ⟨1023, 788, 2, 6, 74⟩,
  ⟨1023, 800, 2, 6, 60⟩,
  ⟨1023, 801, 2, 6, 74⟩,
  ⟨1023, 802, 2, 6, 74⟩,
  ⟨1023, 804, 2, 6, 74⟩,
  ⟨1023, 808, 2, 6, 74⟩,
  ⟨1023, 832, 2, 6, 60⟩,
  ⟨1023, 834, 2, 6, 74⟩,
  ⟨1023, 836, 2, 6, 74⟩,
  ⟨1023, 840, 2, 6, 74⟩,
  ⟨1023, 848, 2, 6, 74⟩,
  ⟨1023, 896, 2, 6, 60⟩,
  ⟨1023, 897, 2, 6, 74⟩,
  ⟨1023, 898, 2, 6, 74⟩,
  ⟨1023, 900, 2, 6, 74⟩,
  ⟨1023, 904, 2, 6, 74⟩,
  ⟨1023, 912, 2, 6, 74⟩,
  ⟨1023, 928, 2, 6, 74⟩,
  ⟨1023, 960, 2, 6, 74⟩]

theorem erdos1011PriceS10A4L7Range1023J2Keys : erdos1011PriceS10A4L7Range1023J2Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1023J2Domain 1023 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1023J2Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1023J2Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1023J2 {R J : Nat}
    (hR : 1023 ≤ R ∧ R < 1024) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 769 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1023J2Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1023J2Keys erdos1011PriceS10A4L7Range1023J2Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1023J2
