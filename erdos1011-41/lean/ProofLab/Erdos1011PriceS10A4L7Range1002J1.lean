import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range1002J1Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (928 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range1002J1Table : List Erdos1011PriceWitness := [
  ⟨1002, 928, 2, 8, 70⟩,
  ⟨1002, 960, 2, 8, 70⟩]

theorem erdos1011PriceS10A4L7Range1002J1Keys : erdos1011PriceS10A4L7Range1002J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range1002J1Domain 1002 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range1002J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range1002J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range1002J1 {R J : Nat}
    (hR : 1002 ≤ R ∧ R < 1003) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hJrange : 928 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L7Range1002J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range1002J1Keys erdos1011PriceS10A4L7Range1002J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range1002J1
