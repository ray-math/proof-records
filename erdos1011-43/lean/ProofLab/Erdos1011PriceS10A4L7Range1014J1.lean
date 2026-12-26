import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1014J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (676 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1014J1Table : List Erdos1011PriceWitness := [
  ⟨1014, 676, 2, 8, 88⟩,
  ⟨1014, 704, 3, 6, 82⟩,
  ⟨1014, 706, 3, 8, 94⟩,
  ⟨1014, 708, 3, 6, 94⟩,
  ⟨1014, 720, 3, 6, 94⟩,
  ⟨1014, 768, 3, 6, 66⟩,
  ⟨1014, 770, 3, 6, 82⟩,
  ⟨1014, 772, 3, 6, 82⟩,
  ⟨1014, 784, 3, 6, 82⟩,
  ⟨1014, 786, 3, 6, 94⟩,
  ⟨1014, 788, 3, 8, 94⟩,
  ⟨1014, 800, 3, 8, 78⟩,
  ⟨1014, 802, 2, 8, 88⟩,
  ⟨1014, 804, 2, 8, 88⟩,
  ⟨1014, 832, 3, 6, 82⟩,
  ⟨1014, 834, 3, 8, 94⟩,
  ⟨1014, 836, 3, 6, 94⟩,
  ⟨1014, 848, 3, 6, 94⟩,
  ⟨1014, 896, 2, 8, 78⟩,
  ⟨1014, 898, 2, 8, 82⟩,
  ⟨1014, 900, 2, 8, 82⟩,
  ⟨1014, 912, 2, 8, 84⟩,
  ⟨1014, 928, 2, 8, 76⟩,
  ⟨1014, 960, 2, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range1014J1Keys : erdos1011PriceS10A4L7Range1014J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1014J1Domain 1014 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1014J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1014J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1014J1 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 676 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1014J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1014J1Keys erdos1011PriceS10A4L7Range1014J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1014J1
