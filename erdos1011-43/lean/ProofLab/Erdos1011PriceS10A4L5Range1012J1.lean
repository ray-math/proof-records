import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1012J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (720 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1012J1Table : List Erdos1011PriceWitness := [
  ⟨1012, 720, 4, 8, 88⟩,
  ⟨1012, 736, 2, 8, 78⟩,
  ⟨1012, 768, 4, 6, 68⟩,
  ⟨1012, 772, 4, 6, 84⟩,
  ⟨1012, 784, 4, 6, 84⟩,
  ⟨1012, 788, 4, 8, 92⟩,
  ⟨1012, 800, 4, 8, 80⟩,
  ⟨1012, 804, 4, 8, 88⟩,
  ⟨1012, 816, 4, 8, 88⟩,
  ⟨1012, 832, 4, 8, 80⟩,
  ⟨1012, 836, 4, 8, 88⟩,
  ⟨1012, 848, 4, 8, 88⟩,
  ⟨1012, 864, 2, 8, 78⟩,
  ⟨1012, 896, 4, 8, 80⟩,
  ⟨1012, 900, 4, 8, 88⟩,
  ⟨1012, 912, 4, 8, 88⟩,
  ⟨1012, 928, 2, 8, 78⟩,
  ⟨1012, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L5Range1012J1Keys : erdos1011PriceS10A4L5Range1012J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1012J1Domain 1012 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1012J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1012J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1012J1 {R J : Nat}
    (hR : 1012 ≤ R ∧ R < 1013) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 720 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1012J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1012J1Keys erdos1011PriceS10A4L5Range1012J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1012J1
