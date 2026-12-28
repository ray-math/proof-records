import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange885J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (805 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange885J1Table : List Erdos1011PriceWitness := [
  ⟨885, 805, 4, 10, 108⟩,
  ⟨885, 816, 4, 10, 104⟩,
  ⟨885, 820, 4, 10, 108⟩,
  ⟨885, 832, 4, 10, 94⟩,
  ⟨885, 833, 4, 10, 104⟩,
  ⟨885, 836, 4, 10, 104⟩,
  ⟨885, 837, 4, 10, 108⟩,
  ⟨885, 848, 4, 10, 104⟩,
  ⟨885, 852, 4, 10, 108⟩,
  ⟨885, 864, 2, 12, 94⟩,
  ⟨885, 865, 0, 12, 92⟩,
  ⟨885, 868, 0, 12, 92⟩,
  ⟨885, 869, 0, 12, 88⟩,
  ⟨885, 880, 0, 12, 92⟩,
  ⟨885, 884, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange885J1Keys : erdos1011PriceS10A6L5StarRange885J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange885J1Domain 885 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange885J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange885J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange885J1 {R J : Nat}
    (hR : 885 ≤ R ∧ R < 886) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 805 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange885J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange885J1Keys erdos1011PriceS10A6L5StarRange885J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange885J1
