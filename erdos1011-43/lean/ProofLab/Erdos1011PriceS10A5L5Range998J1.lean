import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range998J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (864 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range998J1Table : List Erdos1011PriceWitness := [
  ⟨998, 864, 3, 10, 86⟩,
  ⟨998, 866, 2, 10, 88⟩,
  ⟨998, 868, 2, 10, 88⟩,
  ⟨998, 896, 4, 8, 78⟩,
  ⟨998, 898, 3, 8, 90⟩,
  ⟨998, 900, 3, 8, 90⟩,
  ⟨998, 928, 3, 10, 86⟩,
  ⟨998, 930, 2, 10, 88⟩,
  ⟨998, 932, 2, 10, 88⟩,
  ⟨998, 960, 3, 10, 86⟩,
  ⟨998, 962, 2, 10, 88⟩,
  ⟨998, 964, 2, 10, 88⟩,
  ⟨998, 992, 0, 10, 70⟩]

theorem erdos1011PriceS10A5L5Range998J1Keys : erdos1011PriceS10A5L5Range998J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range998J1Domain 998 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range998J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range998J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range998J1 {R J : Nat}
    (hR : 998 ≤ R ∧ R < 999) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 864 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range998J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range998J1Keys erdos1011PriceS10A5L5Range998J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range998J1
