import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range983J1Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (848 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range983J1Table : List Erdos1011PriceWitness := [
  ⟨983, 848, 3, 7, 99⟩,
  ⟨983, 850, 3, 8, 104⟩,
  ⟨983, 852, 3, 8, 106⟩]

theorem erdos1011PriceS10A5L9Range983J1Keys : erdos1011PriceS10A5L9Range983J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range983J1Domain 983 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range983J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range983J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range983J1 {R J : Nat}
    (hR : 983 ≤ R ∧ R < 984) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hJrange : 848 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L9Range983J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range983J1Keys erdos1011PriceS10A5L9Range983J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range983J1
