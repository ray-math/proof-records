import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range950J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (816 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range950J1Table : List Erdos1011PriceWitness := [
  ⟨950, 816, 4, 10, 102⟩,
  ⟨950, 818, 4, 10, 102⟩,
  ⟨950, 820, 4, 10, 102⟩,
  ⟨950, 896, 4, 10, 92⟩,
  ⟨950, 898, 4, 10, 100⟩,
  ⟨950, 900, 4, 10, 100⟩,
  ⟨950, 912, 4, 10, 102⟩,
  ⟨950, 914, 4, 10, 102⟩,
  ⟨950, 916, 4, 10, 102⟩,
  ⟨950, 928, 2, 10, 86⟩,
  ⟨950, 930, 0, 10, 82⟩,
  ⟨950, 932, 0, 10, 82⟩,
  ⟨950, 944, 0, 10, 82⟩]

theorem erdos1011PriceS10A5L5Range950J1Keys : erdos1011PriceS10A5L5Range950J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range950J1Domain 950 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range950J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range950J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range950J1 {R J : Nat}
    (hR : 950 ≤ R ∧ R < 951) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 816 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range950J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range950J1Keys erdos1011PriceS10A5L5Range950J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range950J1
