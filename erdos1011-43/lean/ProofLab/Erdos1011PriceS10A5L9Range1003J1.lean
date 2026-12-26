import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range1003J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (834 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range1003J1Table : List Erdos1011PriceWitness := [
  ⟨1003, 834, 3, 8, 97⟩,
  ⟨1003, 840, 3, 8, 96⟩,
  ⟨1003, 842, 3, 8, 104⟩]

theorem erdos1011PriceS10A5L9Range1003J1Keys : erdos1011PriceS10A5L9Range1003J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range1003J1Domain 1003 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range1003J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range1003J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range1003J1 {R J : Nat}
    (hR : 1003 ≤ R ∧ R < 1004) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 834 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range1003J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range1003J1Keys erdos1011PriceS10A5L9Range1003J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range1003J1
