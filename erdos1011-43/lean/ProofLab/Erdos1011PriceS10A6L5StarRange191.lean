import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange191Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange191Table : List Erdos1011PriceWitness := [
  ⟨191, 1, 6, 6, 56⟩,
  ⟨191, 2, 6, 6, 56⟩,
  ⟨191, 4, 6, 6, 56⟩,
  ⟨191, 5, 6, 8, 88⟩,
  ⟨191, 8, 6, 6, 56⟩,
  ⟨191, 9, 6, 8, 88⟩,
  ⟨191, 10, 6, 8, 88⟩,
  ⟨191, 16, 6, 6, 56⟩,
  ⟨191, 18, 6, 8, 88⟩,
  ⟨191, 20, 6, 8, 88⟩,
  ⟨191, 32, 6, 6, 56⟩,
  ⟨191, 33, 6, 8, 88⟩,
  ⟨191, 34, 6, 8, 88⟩,
  ⟨191, 36, 6, 8, 88⟩,
  ⟨191, 37, 6, 10, 112⟩,
  ⟨191, 40, 6, 8, 88⟩,
  ⟨191, 41, 6, 10, 112⟩,
  ⟨191, 42, 6, 10, 112⟩,
  ⟨191, 48, 6, 8, 88⟩,
  ⟨191, 50, 6, 10, 112⟩,
  ⟨191, 52, 6, 10, 112⟩,
  ⟨191, 128, 6, 6, 56⟩,
  ⟨191, 129, 6, 8, 88⟩,
  ⟨191, 130, 6, 8, 88⟩,
  ⟨191, 132, 6, 8, 88⟩,
  ⟨191, 133, 6, 10, 112⟩,
  ⟨191, 136, 6, 8, 88⟩,
  ⟨191, 137, 6, 10, 112⟩,
  ⟨191, 138, 6, 10, 112⟩,
  ⟨191, 144, 6, 8, 88⟩,
  ⟨191, 146, 6, 10, 112⟩,
  ⟨191, 148, 6, 10, 112⟩,
  ⟨191, 160, 6, 8, 88⟩,
  ⟨191, 161, 6, 10, 112⟩,
  ⟨191, 162, 6, 10, 112⟩,
  ⟨191, 164, 6, 10, 112⟩,
  ⟨191, 165, 5, 12, 126⟩,
  ⟨191, 168, 6, 10, 112⟩,
  ⟨191, 169, 5, 12, 126⟩,
  ⟨191, 170, 5, 12, 126⟩,
  ⟨191, 176, 6, 10, 112⟩,
  ⟨191, 178, 5, 12, 126⟩,
  ⟨191, 180, 5, 12, 126⟩,
  ⟨192, 64, 10, 12, 32⟩,
  ⟨192, 128, 10, 12, 32⟩,
  ⟨192, 192, 0, 12, 24⟩,
  ⟨193, 1, 10, 10, 42⟩,
  ⟨193, 64, 10, 12, 38⟩,
  ⟨193, 65, 10, 12, 50⟩,
  ⟨193, 128, 10, 12, 38⟩,
  ⟨193, 129, 10, 12, 50⟩,
  ⟨193, 192, 8, 12, 44⟩,
  ⟨193, 193, 0, 12, 36⟩,
  ⟨194, 2, 10, 10, 42⟩,
  ⟨194, 64, 10, 12, 38⟩,
  ⟨194, 66, 10, 12, 50⟩,
  ⟨194, 128, 10, 12, 38⟩,
  ⟨194, 130, 10, 12, 50⟩,
  ⟨194, 192, 8, 12, 44⟩,
  ⟨194, 194, 0, 12, 36⟩,
  ⟨195, 1, 10, 10, 44⟩,
  ⟨195, 2, 10, 10, 44⟩,
  ⟨195, 64, 10, 10, 44⟩,
  ⟨195, 65, 10, 12, 66⟩,
  ⟨195, 66, 10, 12, 66⟩,
  ⟨195, 128, 10, 10, 44⟩,
  ⟨195, 129, 10, 12, 66⟩,
  ⟨195, 130, 10, 12, 66⟩,
  ⟨195, 192, 8, 12, 64⟩,
  ⟨195, 193, 8, 12, 64⟩,
  ⟨195, 194, 8, 12, 64⟩,
  ⟨196, 4, 10, 10, 42⟩,
  ⟨196, 64, 10, 12, 38⟩,
  ⟨196, 68, 10, 12, 50⟩,
  ⟨196, 128, 10, 12, 38⟩,
  ⟨196, 132, 10, 12, 50⟩,
  ⟨196, 192, 8, 12, 44⟩,
  ⟨196, 196, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L5StarRange191Keys : erdos1011PriceS10A6L5StarRange191Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange191Domain 191 6 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange191Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange191Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange191 {R J : Nat}
    (hR : 191 ≤ R ∧ R < 197) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange191Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange191Keys erdos1011PriceS10A6L5StarRange191Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange191
