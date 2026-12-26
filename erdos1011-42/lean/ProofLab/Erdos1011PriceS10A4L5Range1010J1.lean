import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1010J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (720 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1010J1Table : List Erdos1011PriceWitness := [
  ⟨1010, 720, 4, 8, 88⟩,
  ⟨1010, 736, 2, 8, 78⟩,
  ⟨1010, 768, 4, 6, 68⟩,
  ⟨1010, 770, 4, 6, 84⟩,
  ⟨1010, 784, 4, 6, 84⟩,
  ⟨1010, 786, 4, 8, 92⟩,
  ⟨1010, 800, 4, 8, 80⟩,
  ⟨1010, 802, 4, 8, 88⟩,
  ⟨1010, 816, 4, 8, 88⟩,
  ⟨1010, 832, 4, 8, 80⟩,
  ⟨1010, 834, 4, 8, 88⟩,
  ⟨1010, 848, 4, 8, 88⟩,
  ⟨1010, 864, 2, 8, 78⟩,
  ⟨1010, 896, 4, 8, 80⟩,
  ⟨1010, 898, 4, 8, 88⟩,
  ⟨1010, 912, 4, 8, 88⟩,
  ⟨1010, 928, 2, 8, 78⟩,
  ⟨1010, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L5Range1010J1Keys : erdos1011PriceS10A4L5Range1010J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1010J1Domain 1010 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1010J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1010J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1010J1 {R J : Nat}
    (hR : 1010 ≤ R ∧ R < 1011) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 720 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1010J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1010J1Keys erdos1011PriceS10A4L5Range1010J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1010J1
