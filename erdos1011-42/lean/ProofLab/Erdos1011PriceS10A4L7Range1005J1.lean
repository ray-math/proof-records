import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1005J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (676 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1005J1Table : List Erdos1011PriceWitness := [
  ⟨1005, 676, 3, 6, 94⟩,
  ⟨1005, 680, 3, 8, 94⟩,
  ⟨1005, 704, 3, 8, 78⟩,
  ⟨1005, 708, 2, 8, 88⟩,
  ⟨1005, 712, 2, 8, 88⟩,
  ⟨1005, 768, 3, 6, 66⟩,
  ⟨1005, 769, 3, 6, 82⟩,
  ⟨1005, 772, 3, 6, 82⟩,
  ⟨1005, 773, 3, 8, 94⟩,
  ⟨1005, 776, 3, 6, 82⟩,
  ⟨1005, 777, 3, 6, 94⟩,
  ⟨1005, 800, 3, 6, 82⟩,
  ⟨1005, 801, 3, 6, 94⟩,
  ⟨1005, 804, 3, 6, 94⟩,
  ⟨1005, 808, 3, 8, 94⟩,
  ⟨1005, 832, 3, 8, 78⟩,
  ⟨1005, 836, 2, 8, 88⟩,
  ⟨1005, 840, 2, 8, 88⟩,
  ⟨1005, 896, 2, 8, 78⟩,
  ⟨1005, 897, 2, 8, 84⟩,
  ⟨1005, 900, 2, 8, 82⟩,
  ⟨1005, 904, 2, 8, 82⟩,
  ⟨1005, 928, 2, 8, 84⟩,
  ⟨1005, 960, 2, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range1005J1Keys : erdos1011PriceS10A4L7Range1005J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1005J1Domain 1005 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1005J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1005J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1005J1 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 676 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1005J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1005J1Keys erdos1011PriceS10A4L7Range1005J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1005J1
