import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange341Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange341Table : List Erdos1011PriceWitness := [
  ⟨341, 1, 10, 8, 54⟩,
  ⟨341, 4, 10, 6, 52⟩,
  ⟨341, 5, 10, 8, 84⟩,
  ⟨341, 16, 10, 8, 54⟩,
  ⟨341, 20, 10, 8, 84⟩,
  ⟨341, 64, 10, 10, 54⟩,
  ⟨341, 65, 10, 10, 86⟩,
  ⟨341, 68, 10, 10, 84⟩,
  ⟨341, 69, 10, 10, 98⟩,
  ⟨341, 80, 10, 10, 86⟩,
  ⟨341, 84, 10, 10, 98⟩,
  ⟨341, 256, 10, 10, 54⟩,
  ⟨341, 257, 10, 10, 86⟩,
  ⟨341, 260, 10, 10, 84⟩,
  ⟨341, 261, 10, 10, 98⟩,
  ⟨341, 272, 10, 10, 86⟩,
  ⟨341, 276, 10, 10, 98⟩,
  ⟨341, 320, 8, 12, 76⟩,
  ⟨341, 321, 6, 12, 86⟩,
  ⟨341, 324, 8, 12, 88⟩,
  ⟨341, 325, 8, 12, 82⟩,
  ⟨341, 336, 6, 12, 86⟩,
  ⟨341, 340, 8, 12, 82⟩,
  ⟨342, 2, 10, 8, 54⟩,
  ⟨342, 4, 10, 8, 54⟩,
  ⟨342, 16, 10, 6, 52⟩,
  ⟨342, 18, 10, 8, 84⟩,
  ⟨342, 20, 10, 8, 84⟩,
  ⟨342, 64, 10, 10, 54⟩,
  ⟨342, 66, 10, 10, 86⟩,
  ⟨342, 68, 10, 10, 86⟩,
  ⟨342, 80, 10, 10, 84⟩,
  ⟨342, 82, 10, 10, 98⟩,
  ⟨342, 84, 10, 10, 98⟩,
  ⟨342, 256, 10, 10, 54⟩,
  ⟨342, 258, 10, 10, 86⟩,
  ⟨342, 260, 10, 10, 86⟩,
  ⟨342, 272, 10, 10, 84⟩,
  ⟨342, 274, 10, 10, 98⟩,
  ⟨342, 276, 10, 10, 98⟩,
  ⟨342, 320, 8, 12, 76⟩,
  ⟨342, 322, 6, 12, 86⟩,
  ⟨342, 324, 6, 12, 86⟩,
  ⟨342, 336, 8, 12, 88⟩,
  ⟨342, 338, 8, 12, 82⟩,
  ⟨342, 340, 8, 12, 82⟩,
  ⟨343, 1, 8, 8, 56⟩,
  ⟨343, 2, 8, 8, 56⟩,
  ⟨343, 4, 8, 6, 56⟩,
  ⟨343, 5, 8, 8, 90⟩,
  ⟨343, 16, 8, 6, 56⟩,
  ⟨343, 18, 8, 8, 90⟩,
  ⟨343, 20, 8, 8, 90⟩,
  ⟨343, 64, 8, 8, 56⟩,
  ⟨343, 65, 8, 10, 90⟩,
  ⟨343, 66, 8, 10, 90⟩,
  ⟨343, 68, 8, 8, 90⟩,
  ⟨343, 69, 8, 10, 110⟩,
  ⟨343, 80, 8, 8, 90⟩,
  ⟨343, 82, 8, 10, 110⟩,
  ⟨343, 84, 8, 10, 110⟩,
  ⟨343, 256, 8, 8, 56⟩,
  ⟨343, 257, 8, 10, 90⟩,
  ⟨343, 258, 8, 10, 90⟩,
  ⟨343, 260, 8, 8, 90⟩,
  ⟨343, 261, 8, 10, 110⟩,
  ⟨343, 272, 8, 8, 90⟩,
  ⟨343, 274, 8, 10, 110⟩,
  ⟨343, 276, 8, 10, 110⟩,
  ⟨343, 320, 8, 10, 90⟩,
  ⟨343, 321, 6, 12, 106⟩,
  ⟨343, 322, 6, 12, 106⟩,
  ⟨343, 324, 8, 10, 110⟩,
  ⟨343, 325, 6, 12, 110⟩,
  ⟨343, 336, 8, 10, 110⟩,
  ⟨343, 338, 6, 12, 110⟩,
  ⟨343, 340, 8, 12, 116⟩]

theorem erdos1011PriceS10A6L5StarRange341Keys : erdos1011PriceS10A6L5StarRange341Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange341Domain 341 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange341Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange341Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange341 {R J : Nat}
    (hR : 341 ≤ R ∧ R < 344) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange341Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange341Keys erdos1011PriceS10A6L5StarRange341Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange341
