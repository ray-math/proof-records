import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange875J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (808 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange875J1Table : List Erdos1011PriceWitness := [
  ⟨875, 808, 4, 10, 104⟩,
  ⟨875, 809, 4, 10, 108⟩,
  ⟨875, 810, 4, 10, 108⟩,
  ⟨875, 832, 4, 10, 94⟩,
  ⟨875, 833, 4, 10, 104⟩,
  ⟨875, 834, 4, 10, 104⟩,
  ⟨875, 840, 4, 10, 104⟩,
  ⟨875, 841, 4, 10, 108⟩,
  ⟨875, 842, 4, 10, 108⟩,
  ⟨875, 864, 2, 12, 94⟩,
  ⟨875, 865, 0, 12, 92⟩,
  ⟨875, 866, 0, 12, 92⟩,
  ⟨875, 872, 0, 12, 92⟩,
  ⟨875, 873, 0, 12, 88⟩,
  ⟨875, 874, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange875J1Keys : erdos1011PriceS10A6L5StarRange875J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange875J1Domain 875 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange875J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange875J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange875J1 {R J : Nat}
    (hR : 875 ≤ R ∧ R < 876) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 808 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange875J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange875J1Keys erdos1011PriceS10A6L5StarRange875J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange875J1
