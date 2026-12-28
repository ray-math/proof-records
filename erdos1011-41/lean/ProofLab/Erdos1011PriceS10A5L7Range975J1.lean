import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range975J1Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (772 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range975J1Table : List Erdos1011PriceWitness := [
  ⟨975, 772, 3, 7, 76⟩,
  ⟨975, 773, 3, 8, 90⟩,
  ⟨975, 776, 3, 7, 76⟩,
  ⟨975, 777, 3, 8, 89⟩,
  ⟨975, 778, 3, 8, 89⟩,
  ⟨975, 832, 3, 7, 76⟩,
  ⟨975, 834, 3, 8, 89⟩,
  ⟨975, 836, 3, 8, 89⟩,
  ⟨975, 840, 3, 7, 87⟩,
  ⟨975, 842, 3, 8, 97⟩,
  ⟨975, 896, 3, 7, 76⟩,
  ⟨975, 897, 2, 8, 86⟩,
  ⟨975, 898, 2, 8, 88⟩,
  ⟨975, 900, 2, 8, 86⟩,
  ⟨975, 901, 2, 10, 92⟩,
  ⟨975, 904, 2, 8, 88⟩,
  ⟨975, 905, 2, 10, 94⟩,
  ⟨975, 906, 2, 10, 96⟩,
  ⟨975, 960, 2, 8, 88⟩,
  ⟨975, 962, 2, 10, 96⟩,
  ⟨975, 964, 2, 10, 94⟩,
  ⟨975, 968, 2, 8, 92⟩]

theorem erdos1011PriceS10A5L7Range975J1Keys : erdos1011PriceS10A5L7Range975J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range975J1Domain 975 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range975J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range975J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range975J1 {R J : Nat}
    (hR : 975 ≤ R ∧ R < 976) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 772 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range975J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range975J1Keys erdos1011PriceS10A5L7Range975J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range975J1
