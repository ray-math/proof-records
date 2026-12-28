import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange217Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange217Table : List Erdos1011PriceWitness := [
  ⟨217, 1, 10, 8, 50⟩,
  ⟨217, 8, 10, 8, 50⟩,
  ⟨217, 9, 8, 10, 80⟩,
  ⟨217, 16, 10, 10, 50⟩,
  ⟨217, 64, 10, 10, 50⟩,
  ⟨217, 65, 8, 10, 80⟩,
  ⟨217, 72, 8, 10, 80⟩,
  ⟨217, 73, 8, 10, 92⟩,
  ⟨217, 80, 8, 10, 80⟩,
  ⟨217, 128, 10, 10, 50⟩,
  ⟨217, 129, 8, 10, 80⟩,
  ⟨217, 136, 8, 10, 80⟩,
  ⟨217, 137, 8, 10, 92⟩,
  ⟨217, 144, 8, 10, 80⟩,
  ⟨217, 192, 8, 10, 80⟩,
  ⟨217, 193, 8, 12, 90⟩,
  ⟨217, 200, 8, 12, 90⟩,
  ⟨217, 201, 8, 12, 84⟩,
  ⟨217, 208, 8, 12, 88⟩,
  ⟨218, 2, 10, 6, 52⟩,
  ⟨218, 8, 10, 8, 54⟩,
  ⟨218, 10, 10, 8, 84⟩,
  ⟨218, 16, 10, 8, 54⟩,
  ⟨218, 18, 10, 8, 84⟩,
  ⟨218, 64, 10, 10, 54⟩,
  ⟨218, 66, 10, 10, 84⟩,
  ⟨218, 72, 10, 10, 86⟩,
  ⟨218, 74, 10, 10, 98⟩,
  ⟨218, 80, 10, 10, 86⟩,
  ⟨218, 82, 10, 10, 98⟩,
  ⟨218, 128, 10, 10, 54⟩,
  ⟨218, 130, 10, 10, 84⟩,
  ⟨218, 136, 10, 10, 86⟩,
  ⟨218, 138, 10, 10, 98⟩,
  ⟨218, 144, 10, 10, 86⟩,
  ⟨218, 146, 10, 10, 98⟩,
  ⟨218, 192, 8, 12, 76⟩,
  ⟨218, 194, 8, 12, 88⟩,
  ⟨218, 200, 6, 12, 86⟩,
  ⟨218, 202, 8, 12, 82⟩,
  ⟨218, 208, 6, 12, 86⟩,
  ⟨218, 210, 8, 12, 82⟩,
  ⟨219, 1, 8, 8, 56⟩,
  ⟨219, 2, 8, 6, 56⟩,
  ⟨219, 8, 8, 6, 56⟩,
  ⟨219, 9, 8, 8, 90⟩,
  ⟨219, 10, 8, 8, 90⟩,
  ⟨219, 16, 8, 8, 56⟩,
  ⟨219, 18, 8, 8, 90⟩,
  ⟨219, 64, 8, 8, 56⟩,
  ⟨219, 65, 8, 10, 90⟩,
  ⟨219, 66, 8, 8, 90⟩,
  ⟨219, 72, 8, 8, 90⟩,
  ⟨219, 73, 8, 10, 110⟩,
  ⟨219, 74, 8, 10, 110⟩,
  ⟨219, 80, 8, 10, 90⟩,
  ⟨219, 82, 8, 10, 110⟩,
  ⟨219, 128, 8, 8, 56⟩,
  ⟨219, 129, 8, 10, 90⟩,
  ⟨219, 130, 8, 8, 90⟩,
  ⟨219, 136, 8, 8, 90⟩,
  ⟨219, 137, 8, 10, 110⟩,
  ⟨219, 138, 8, 10, 110⟩,
  ⟨219, 144, 8, 10, 90⟩,
  ⟨219, 146, 8, 10, 110⟩,
  ⟨219, 192, 8, 10, 90⟩,
  ⟨219, 193, 6, 12, 106⟩,
  ⟨219, 194, 8, 10, 110⟩,
  ⟨219, 200, 8, 10, 110⟩,
  ⟨219, 201, 6, 12, 110⟩,
  ⟨219, 202, 8, 12, 116⟩,
  ⟨219, 208, 6, 12, 106⟩,
  ⟨219, 210, 6, 12, 110⟩]

theorem erdos1011PriceS10A6L5StarRange217Keys : erdos1011PriceS10A6L5StarRange217Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange217Domain 217 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange217Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange217Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange217 {R J : Nat}
    (hR : 217 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange217Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange217Keys erdos1011PriceS10A6L5StarRange217Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange217
