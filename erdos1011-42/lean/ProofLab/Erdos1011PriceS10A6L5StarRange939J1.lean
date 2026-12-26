import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange939J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (808 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange939J1Table : List Erdos1011PriceWitness := [
  ⟨939, 808, 4, 10, 104⟩,
  ⟨939, 809, 4, 10, 108⟩,
  ⟨939, 810, 4, 10, 108⟩,
  ⟨939, 896, 4, 10, 94⟩,
  ⟨939, 897, 4, 10, 104⟩,
  ⟨939, 898, 4, 10, 104⟩,
  ⟨939, 904, 4, 10, 104⟩,
  ⟨939, 905, 4, 10, 108⟩,
  ⟨939, 906, 4, 10, 108⟩,
  ⟨939, 928, 2, 12, 94⟩,
  ⟨939, 929, 0, 12, 92⟩,
  ⟨939, 930, 0, 12, 92⟩,
  ⟨939, 936, 0, 12, 92⟩,
  ⟨939, 937, 0, 12, 88⟩,
  ⟨939, 938, 0, 12, 88⟩]

theorem erdos1011PriceS10A6L5StarRange939J1Keys : erdos1011PriceS10A6L5StarRange939J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange939J1Domain 939 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange939J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange939J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange939J1 {R J : Nat}
    (hR : 939 ≤ R ∧ R < 940) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 808 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange939J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange939J1Keys erdos1011PriceS10A6L5StarRange939J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange939J1
