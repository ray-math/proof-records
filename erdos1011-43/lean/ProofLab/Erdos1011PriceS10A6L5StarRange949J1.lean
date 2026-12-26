import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange949J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (805 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange949J1Table : List Erdos1011PriceWitness := [
  ⟨949, 805, 4, 10, 108⟩,
  ⟨949, 816, 4, 10, 104⟩,
  ⟨949, 820, 4, 10, 108⟩,
  ⟨949, 896, 4, 10, 94⟩,
  ⟨949, 897, 4, 10, 104⟩,
  ⟨949, 900, 4, 10, 104⟩,
  ⟨949, 901, 4, 10, 108⟩,
  ⟨949, 912, 4, 10, 104⟩,
  ⟨949, 916, 4, 10, 108⟩,
  ⟨949, 928, 2, 12, 94⟩,
  ⟨949, 929, 0, 12, 92⟩,
  ⟨949, 932, 0, 12, 92⟩,
  ⟨949, 933, 0, 12, 88⟩,
  ⟨949, 944, 0, 12, 92⟩,
  ⟨949, 948, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange949J1Keys : erdos1011PriceS10A6L5StarRange949J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange949J1Domain 949 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange949J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange949J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange949J1 {R J : Nat}
    (hR : 949 ≤ R ∧ R < 950) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 805 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange949J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange949J1Keys erdos1011PriceS10A6L5StarRange949J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange949J1
