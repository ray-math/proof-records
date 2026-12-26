import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange747J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (680 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange747J1Table : List Erdos1011PriceWitness := [
  ⟨747, 680, 4, 10, 104⟩,
  ⟨747, 681, 4, 10, 108⟩,
  ⟨747, 682, 4, 10, 108⟩,
  ⟨747, 704, 4, 10, 94⟩,
  ⟨747, 705, 4, 10, 104⟩,
  ⟨747, 706, 4, 10, 104⟩,
  ⟨747, 712, 4, 10, 104⟩,
  ⟨747, 713, 4, 10, 108⟩,
  ⟨747, 714, 4, 10, 108⟩,
  ⟨747, 736, 2, 12, 94⟩,
  ⟨747, 737, 0, 12, 92⟩,
  ⟨747, 738, 0, 12, 92⟩,
  ⟨747, 744, 0, 12, 92⟩,
  ⟨747, 745, 0, 12, 88⟩,
  ⟨747, 746, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange747J1Keys : erdos1011PriceS10A6L5StarRange747J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange747J1Domain 747 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange747J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange747J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange747J1 {R J : Nat}
    (hR : 747 ≤ R ∧ R < 748) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 680 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange747J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange747J1Keys erdos1011PriceS10A6L5StarRange747J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange747J1
