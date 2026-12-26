import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range703J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (677 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range703J1Table : List Erdos1011PriceWitness := [
  ⟨703, 677, 3, 10, 114⟩,
  ⟨703, 680, 4, 10, 112⟩,
  ⟨703, 681, 3, 10, 114⟩,
  ⟨703, 682, 3, 10, 114⟩,
  ⟨703, 688, 4, 10, 112⟩,
  ⟨703, 690, 3, 10, 114⟩,
  ⟨703, 692, 3, 10, 114⟩]

theorem erdos1011PriceS10A5L5Range703J1Keys : erdos1011PriceS10A5L5Range703J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range703J1Domain 703 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range703J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range703J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range703J1 {R J : Nat}
    (hR : 703 ≤ R ∧ R < 704) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 677 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range703J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range703J1Keys erdos1011PriceS10A5L5Range703J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range703J1
