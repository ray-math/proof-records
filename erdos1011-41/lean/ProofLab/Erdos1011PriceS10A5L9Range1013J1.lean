import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1013J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (836 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1013J1Table : List Erdos1011PriceWitness := [
  ⟨1013, 836, 3, 8, 96⟩,
  ⟨1013, 848, 3, 8, 97⟩,
  ⟨1013, 852, 3, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range1013J1Keys : erdos1011PriceS10A5L9Range1013J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1013J1Domain 1013 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1013J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1013J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1013J1 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 836 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1013J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1013J1Keys erdos1011PriceS10A5L9Range1013J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1013J1
