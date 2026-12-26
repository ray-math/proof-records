import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1001J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (712 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1001J1Table : List Erdos1011PriceWitness := [
  ⟨1001, 712, 4, 8, 88⟩,
  ⟨1001, 736, 2, 8, 78⟩,
  ⟨1001, 768, 4, 6, 68⟩,
  ⟨1001, 769, 4, 6, 84⟩,
  ⟨1001, 776, 4, 6, 84⟩,
  ⟨1001, 777, 4, 8, 92⟩,
  ⟨1001, 800, 4, 8, 80⟩,
  ⟨1001, 801, 4, 8, 88⟩,
  ⟨1001, 808, 4, 8, 88⟩,
  ⟨1001, 832, 4, 8, 80⟩,
  ⟨1001, 833, 4, 8, 88⟩,
  ⟨1001, 840, 4, 8, 88⟩,
  ⟨1001, 864, 2, 8, 78⟩,
  ⟨1001, 896, 4, 8, 80⟩,
  ⟨1001, 897, 4, 8, 88⟩,
  ⟨1001, 904, 4, 8, 88⟩,
  ⟨1001, 928, 2, 8, 78⟩,
  ⟨1001, 960, 2, 8, 78⟩]

theorem erdos1011PriceS10A4L5Range1001J1Keys : erdos1011PriceS10A4L5Range1001J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1001J1Domain 1001 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1001J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1001J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1001J1 {R J : Nat}
    (hR : 1001 ≤ R ∧ R < 1002) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 712 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1001J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1001J1Keys erdos1011PriceS10A4L5Range1001J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1001J1
