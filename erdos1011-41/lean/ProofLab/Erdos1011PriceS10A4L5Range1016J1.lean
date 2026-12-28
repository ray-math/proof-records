import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range1016J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (928 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range1016J1Table : List Erdos1011PriceWitness := [
  ⟨1016, 928, 3, 8, 78⟩,
  ⟨1016, 960, 3, 8, 78⟩]

theorem erdos1011PriceS10A4L5Range1016J1Keys : erdos1011PriceS10A4L5Range1016J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range1016J1Domain 1016 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range1016J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range1016J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range1016J1 {R J : Nat}
    (hR : 1016 ≤ R ∧ R < 1017) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 928 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range1016J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range1016J1Keys erdos1011PriceS10A4L5Range1016J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range1016J1
