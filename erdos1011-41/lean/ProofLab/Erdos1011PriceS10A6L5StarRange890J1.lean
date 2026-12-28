import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange890J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (810 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange890J1Table : List Erdos1011PriceWitness := [
  ⟨890, 810, 4, 10, 108⟩,
  ⟨890, 816, 4, 10, 104⟩,
  ⟨890, 818, 4, 10, 108⟩,
  ⟨890, 832, 4, 10, 94⟩,
  ⟨890, 834, 4, 10, 104⟩,
  ⟨890, 840, 4, 10, 104⟩,
  ⟨890, 842, 4, 10, 108⟩,
  ⟨890, 848, 4, 10, 104⟩,
  ⟨890, 850, 4, 10, 108⟩,
  ⟨890, 864, 2, 12, 94⟩,
  ⟨890, 866, 0, 12, 92⟩,
  ⟨890, 872, 0, 12, 92⟩,
  ⟨890, 874, 0, 12, 88⟩,
  ⟨890, 880, 0, 12, 92⟩,
  ⟨890, 882, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange890J1Keys : erdos1011PriceS10A6L5StarRange890J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange890J1Domain 890 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange890J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange890J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange890J1 {R J : Nat}
    (hR : 890 ≤ R ∧ R < 891) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 810 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange890J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange890J1Keys erdos1011PriceS10A6L5StarRange890J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange890J1
