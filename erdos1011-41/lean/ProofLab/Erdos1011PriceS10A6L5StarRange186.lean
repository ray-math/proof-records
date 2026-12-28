import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange186Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange186Table : List Erdos1011PriceWitness := [
  ⟨186, 2, 10, 6, 52⟩,
  ⟨186, 8, 10, 8, 54⟩,
  ⟨186, 10, 10, 8, 84⟩,
  ⟨186, 16, 10, 8, 54⟩,
  ⟨186, 18, 10, 8, 84⟩,
  ⟨186, 32, 10, 10, 54⟩,
  ⟨186, 34, 10, 10, 84⟩,
  ⟨186, 40, 10, 10, 86⟩,
  ⟨186, 42, 10, 10, 98⟩,
  ⟨186, 48, 10, 10, 86⟩,
  ⟨186, 50, 10, 10, 98⟩,
  ⟨186, 128, 10, 10, 54⟩,
  ⟨186, 130, 10, 10, 84⟩,
  ⟨186, 136, 10, 10, 86⟩,
  ⟨186, 138, 10, 10, 98⟩,
  ⟨186, 144, 10, 10, 86⟩,
  ⟨186, 146, 10, 10, 98⟩,
  ⟨186, 160, 8, 12, 76⟩,
  ⟨186, 162, 8, 12, 88⟩,
  ⟨186, 168, 6, 12, 86⟩,
  ⟨186, 170, 8, 12, 82⟩,
  ⟨186, 176, 6, 12, 86⟩,
  ⟨186, 178, 8, 12, 82⟩,
  ⟨187, 1, 8, 8, 56⟩,
  ⟨187, 2, 8, 6, 56⟩,
  ⟨187, 8, 8, 6, 56⟩,
  ⟨187, 9, 8, 8, 90⟩,
  ⟨187, 10, 8, 8, 90⟩,
  ⟨187, 16, 8, 8, 56⟩,
  ⟨187, 18, 8, 8, 90⟩,
  ⟨187, 32, 8, 8, 56⟩,
  ⟨187, 33, 8, 10, 90⟩,
  ⟨187, 34, 8, 8, 90⟩,
  ⟨187, 40, 8, 8, 90⟩,
  ⟨187, 41, 8, 10, 110⟩,
  ⟨187, 42, 8, 10, 110⟩,
  ⟨187, 48, 8, 10, 90⟩,
  ⟨187, 50, 8, 10, 110⟩,
  ⟨187, 128, 8, 8, 56⟩,
  ⟨187, 129, 8, 10, 90⟩,
  ⟨187, 130, 8, 8, 90⟩,
  ⟨187, 136, 8, 8, 90⟩,
  ⟨187, 137, 8, 10, 110⟩,
  ⟨187, 138, 8, 10, 110⟩,
  ⟨187, 144, 8, 10, 90⟩,
  ⟨187, 146, 8, 10, 110⟩,
  ⟨187, 160, 8, 10, 90⟩,
  ⟨187, 161, 6, 12, 106⟩,
  ⟨187, 162, 8, 10, 110⟩,
  ⟨187, 168, 8, 10, 110⟩,
  ⟨187, 169, 6, 12, 110⟩,
  ⟨187, 170, 8, 12, 116⟩,
  ⟨187, 176, 6, 12, 106⟩,
  ⟨187, 178, 6, 12, 110⟩,
  ⟨188, 4, 10, 8, 50⟩,
  ⟨188, 8, 10, 10, 50⟩,
  ⟨188, 16, 10, 8, 50⟩,
  ⟨188, 20, 8, 10, 80⟩,
  ⟨188, 32, 10, 10, 50⟩,
  ⟨188, 36, 8, 10, 80⟩,
  ⟨188, 40, 8, 10, 80⟩,
  ⟨188, 48, 8, 10, 80⟩,
  ⟨188, 52, 8, 10, 92⟩,
  ⟨188, 128, 10, 10, 50⟩,
  ⟨188, 132, 8, 10, 80⟩,
  ⟨188, 136, 8, 10, 80⟩,
  ⟨188, 144, 8, 10, 80⟩,
  ⟨188, 148, 8, 10, 92⟩,
  ⟨188, 160, 8, 10, 80⟩,
  ⟨188, 164, 8, 12, 90⟩,
  ⟨188, 168, 8, 12, 88⟩,
  ⟨188, 176, 8, 12, 90⟩,
  ⟨188, 180, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange186Keys : erdos1011PriceS10A6L5StarRange186Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange186Domain 186 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange186Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange186Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange186 {R J : Nat}
    (hR : 186 ≤ R ∧ R < 189) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange186Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange186Keys erdos1011PriceS10A6L5StarRange186Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange186
