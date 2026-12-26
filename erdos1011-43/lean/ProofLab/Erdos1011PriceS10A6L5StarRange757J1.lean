import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange757J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (677 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange757J1Table : List Erdos1011PriceWitness := [
  ⟨757, 677, 4, 10, 108⟩,
  ⟨757, 688, 4, 10, 104⟩,
  ⟨757, 692, 4, 10, 108⟩,
  ⟨757, 704, 4, 10, 94⟩,
  ⟨757, 705, 4, 10, 104⟩,
  ⟨757, 708, 4, 10, 104⟩,
  ⟨757, 709, 4, 10, 108⟩,
  ⟨757, 720, 4, 10, 104⟩,
  ⟨757, 724, 4, 10, 108⟩,
  ⟨757, 736, 2, 12, 94⟩,
  ⟨757, 737, 0, 12, 92⟩,
  ⟨757, 740, 0, 12, 92⟩,
  ⟨757, 741, 0, 12, 88⟩,
  ⟨757, 752, 0, 12, 92⟩,
  ⟨757, 756, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange757J1Keys : erdos1011PriceS10A6L5StarRange757J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange757J1Domain 757 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange757J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange757J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange757J1 {R J : Nat}
    (hR : 757 ≤ R ∧ R < 758) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 677 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange757J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange757J1Keys erdos1011PriceS10A6L5StarRange757J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange757J1
