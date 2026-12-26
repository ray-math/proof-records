import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange255J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (229 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange255J1Table : List Erdos1011PriceWitness := [
  ⟨255, 229, 3, 12, 124⟩,
  ⟨255, 232, 4, 10, 114⟩,
  ⟨255, 233, 3, 12, 124⟩,
  ⟨255, 234, 3, 12, 124⟩,
  ⟨255, 240, 4, 10, 114⟩,
  ⟨255, 242, 3, 12, 124⟩,
  ⟨255, 244, 3, 12, 124⟩]

theorem erdos1011PriceS10A6L5StarRange255J1Keys : erdos1011PriceS10A6L5StarRange255J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange255J1Domain 255 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange255J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange255J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange255J1 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 256) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 229 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange255J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange255J1Keys erdos1011PriceS10A6L5StarRange255J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange255J1
