import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange120Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange120Table : List Erdos1011PriceWitness := [
  ⟨120, 8, 10, 10, 44⟩,
  ⟨120, 16, 10, 10, 44⟩,
  ⟨120, 32, 10, 10, 44⟩,
  ⟨120, 40, 10, 12, 66⟩,
  ⟨120, 48, 10, 12, 66⟩,
  ⟨120, 64, 10, 10, 44⟩,
  ⟨120, 72, 10, 12, 66⟩,
  ⟨120, 80, 10, 12, 66⟩,
  ⟨120, 96, 8, 12, 64⟩,
  ⟨120, 104, 8, 12, 64⟩,
  ⟨120, 112, 8, 12, 64⟩,
  ⟨121, 1, 10, 8, 50⟩,
  ⟨121, 8, 10, 8, 50⟩,
  ⟨121, 9, 8, 10, 80⟩,
  ⟨121, 16, 10, 10, 50⟩,
  ⟨121, 32, 10, 10, 50⟩,
  ⟨121, 33, 8, 10, 80⟩,
  ⟨121, 40, 8, 10, 80⟩,
  ⟨121, 41, 8, 10, 92⟩,
  ⟨121, 48, 8, 10, 80⟩,
  ⟨121, 64, 10, 10, 50⟩,
  ⟨121, 65, 8, 10, 80⟩,
  ⟨121, 72, 8, 10, 80⟩,
  ⟨121, 73, 8, 10, 92⟩,
  ⟨121, 80, 8, 10, 80⟩,
  ⟨121, 96, 8, 10, 80⟩,
  ⟨121, 97, 8, 12, 90⟩,
  ⟨121, 104, 8, 12, 90⟩,
  ⟨121, 105, 8, 12, 84⟩,
  ⟨121, 112, 8, 12, 88⟩,
  ⟨122, 2, 10, 6, 52⟩,
  ⟨122, 8, 10, 8, 54⟩,
  ⟨122, 10, 10, 8, 84⟩,
  ⟨122, 16, 10, 8, 54⟩,
  ⟨122, 18, 10, 8, 84⟩,
  ⟨122, 32, 10, 10, 54⟩,
  ⟨122, 34, 10, 10, 84⟩,
  ⟨122, 40, 10, 10, 86⟩,
  ⟨122, 42, 10, 10, 98⟩,
  ⟨122, 48, 10, 10, 86⟩,
  ⟨122, 50, 10, 10, 98⟩,
  ⟨122, 64, 10, 10, 54⟩,
  ⟨122, 66, 10, 10, 84⟩,
  ⟨122, 72, 10, 10, 86⟩,
  ⟨122, 74, 10, 10, 98⟩,
  ⟨122, 80, 10, 10, 86⟩,
  ⟨122, 82, 10, 10, 98⟩,
  ⟨122, 96, 8, 12, 76⟩,
  ⟨122, 98, 8, 12, 88⟩,
  ⟨122, 104, 6, 12, 86⟩,
  ⟨122, 106, 8, 12, 82⟩,
  ⟨122, 112, 6, 12, 86⟩,
  ⟨122, 114, 8, 12, 82⟩]

theorem erdos1011PriceS10A6L5StarRange120Keys : erdos1011PriceS10A6L5StarRange120Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange120Domain 120 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange120Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange120Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange120 {R J : Nat}
    (hR : 120 ≤ R ∧ R < 123) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange120Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange120Keys erdos1011PriceS10A6L5StarRange120Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange120
