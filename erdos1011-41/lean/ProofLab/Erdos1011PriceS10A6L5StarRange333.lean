import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange333Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange333Table : List Erdos1011PriceWitness := [
  ⟨333, 1, 10, 6, 52⟩,
  ⟨333, 4, 10, 8, 54⟩,
  ⟨333, 5, 10, 8, 84⟩,
  ⟨333, 8, 10, 8, 54⟩,
  ⟨333, 9, 10, 8, 84⟩,
  ⟨333, 64, 10, 10, 54⟩,
  ⟨333, 65, 10, 10, 84⟩,
  ⟨333, 68, 10, 10, 86⟩,
  ⟨333, 69, 10, 10, 98⟩,
  ⟨333, 72, 10, 10, 86⟩,
  ⟨333, 73, 10, 10, 98⟩,
  ⟨333, 256, 10, 10, 54⟩,
  ⟨333, 257, 10, 10, 84⟩,
  ⟨333, 260, 10, 10, 86⟩,
  ⟨333, 261, 10, 10, 98⟩,
  ⟨333, 264, 10, 10, 86⟩,
  ⟨333, 265, 10, 10, 98⟩,
  ⟨333, 320, 8, 12, 76⟩,
  ⟨333, 321, 8, 12, 88⟩,
  ⟨333, 324, 6, 12, 86⟩,
  ⟨333, 325, 8, 12, 82⟩,
  ⟨333, 328, 6, 12, 86⟩,
  ⟨333, 329, 8, 12, 82⟩,
  ⟨334, 2, 10, 8, 50⟩,
  ⟨334, 4, 10, 10, 50⟩,
  ⟨334, 8, 10, 8, 50⟩,
  ⟨334, 10, 8, 10, 80⟩,
  ⟨334, 64, 10, 10, 50⟩,
  ⟨334, 66, 8, 10, 80⟩,
  ⟨334, 68, 8, 10, 80⟩,
  ⟨334, 72, 8, 10, 80⟩,
  ⟨334, 74, 8, 10, 92⟩,
  ⟨334, 256, 10, 10, 50⟩,
  ⟨334, 258, 8, 10, 80⟩,
  ⟨334, 260, 8, 10, 80⟩,
  ⟨334, 264, 8, 10, 80⟩,
  ⟨334, 266, 8, 10, 92⟩,
  ⟨334, 320, 8, 10, 80⟩,
  ⟨334, 322, 8, 12, 90⟩,
  ⟨334, 324, 8, 12, 88⟩,
  ⟨334, 328, 8, 12, 90⟩,
  ⟨334, 330, 8, 12, 84⟩,
  ⟨335, 1, 8, 6, 56⟩,
  ⟨335, 2, 8, 8, 56⟩,
  ⟨335, 4, 8, 8, 56⟩,
  ⟨335, 5, 8, 8, 90⟩,
  ⟨335, 8, 8, 6, 56⟩,
  ⟨335, 9, 8, 8, 90⟩,
  ⟨335, 10, 8, 8, 90⟩,
  ⟨335, 64, 8, 8, 56⟩,
  ⟨335, 65, 8, 8, 90⟩,
  ⟨335, 66, 8, 10, 90⟩,
  ⟨335, 68, 8, 10, 90⟩,
  ⟨335, 69, 8, 10, 110⟩,
  ⟨335, 72, 8, 8, 90⟩,
  ⟨335, 73, 8, 10, 110⟩,
  ⟨335, 74, 8, 10, 110⟩,
  ⟨335, 256, 8, 8, 56⟩,
  ⟨335, 257, 8, 8, 90⟩,
  ⟨335, 258, 8, 10, 90⟩,
  ⟨335, 260, 8, 10, 90⟩,
  ⟨335, 261, 8, 10, 110⟩,
  ⟨335, 264, 8, 8, 90⟩,
  ⟨335, 265, 8, 10, 110⟩,
  ⟨335, 266, 8, 10, 110⟩,
  ⟨335, 320, 8, 10, 90⟩,
  ⟨335, 321, 8, 10, 110⟩,
  ⟨335, 322, 6, 12, 106⟩,
  ⟨335, 324, 6, 12, 106⟩,
  ⟨335, 325, 6, 12, 110⟩,
  ⟨335, 328, 8, 10, 110⟩,
  ⟨335, 329, 8, 12, 116⟩,
  ⟨335, 330, 6, 12, 110⟩,
  ⟨336, 16, 10, 10, 42⟩,
  ⟨336, 64, 10, 12, 38⟩,
  ⟨336, 80, 10, 12, 50⟩,
  ⟨336, 256, 10, 12, 38⟩,
  ⟨336, 272, 10, 12, 50⟩,
  ⟨336, 320, 8, 12, 44⟩,
  ⟨336, 336, 0, 12, 36⟩]

theorem erdos1011PriceS10A6L5StarRange333Keys : erdos1011PriceS10A6L5StarRange333Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange333Domain 333 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange333Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange333Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange333 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 337) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange333Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange333Keys erdos1011PriceS10A6L5StarRange333Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange333
