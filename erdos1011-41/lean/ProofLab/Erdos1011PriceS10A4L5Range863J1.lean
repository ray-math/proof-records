import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range863J1Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (840 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range863J1Table : List Erdos1011PriceWitness := [
  ⟨863, 840, 4, 8, 104⟩,
  ⟨863, 848, 4, 8, 104⟩]

theorem erdos1011PriceS10A4L5Range863J1Keys : erdos1011PriceS10A4L5Range863J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range863J1Domain 863 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range863J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range863J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range863J1 {R J : Nat}
    (hR : 863 ≤ R ∧ R < 864) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hJrange : 840 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A4L5Range863J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range863J1Keys erdos1011PriceS10A4L5Range863J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range863J1
