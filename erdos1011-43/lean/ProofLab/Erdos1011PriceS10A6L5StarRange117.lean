import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange117Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange117Table : List Erdos1011PriceWitness := [
  ⟨117, 1, 10, 8, 54⟩,
  ⟨117, 4, 10, 6, 52⟩,
  ⟨117, 5, 10, 8, 84⟩,
  ⟨117, 16, 10, 8, 54⟩,
  ⟨117, 20, 10, 8, 84⟩,
  ⟨117, 32, 10, 10, 54⟩,
  ⟨117, 33, 10, 10, 86⟩,
  ⟨117, 36, 10, 10, 84⟩,
  ⟨117, 37, 10, 10, 98⟩,
  ⟨117, 48, 10, 10, 86⟩,
  ⟨117, 52, 10, 10, 98⟩,
  ⟨117, 64, 10, 10, 54⟩,
  ⟨117, 65, 10, 10, 86⟩,
  ⟨117, 68, 10, 10, 84⟩,
  ⟨117, 69, 10, 10, 98⟩,
  ⟨117, 80, 10, 10, 86⟩,
  ⟨117, 84, 10, 10, 98⟩,
  ⟨117, 96, 8, 12, 76⟩,
  ⟨117, 97, 6, 12, 86⟩,
  ⟨117, 100, 8, 12, 88⟩,
  ⟨117, 101, 8, 12, 82⟩,
  ⟨117, 112, 6, 12, 86⟩,
  ⟨117, 116, 8, 12, 82⟩,
  ⟨118, 2, 10, 8, 54⟩,
  ⟨118, 4, 10, 8, 54⟩,
  ⟨118, 16, 10, 6, 52⟩,
  ⟨118, 18, 10, 8, 84⟩,
  ⟨118, 20, 10, 8, 84⟩,
  ⟨118, 32, 10, 10, 54⟩,
  ⟨118, 34, 10, 10, 86⟩,
  ⟨118, 36, 10, 10, 86⟩,
  ⟨118, 48, 10, 10, 84⟩,
  ⟨118, 50, 10, 10, 98⟩,
  ⟨118, 52, 10, 10, 98⟩,
  ⟨118, 64, 10, 10, 54⟩,
  ⟨118, 66, 10, 10, 86⟩,
  ⟨118, 68, 10, 10, 86⟩,
  ⟨118, 80, 10, 10, 84⟩,
  ⟨118, 82, 10, 10, 98⟩,
  ⟨118, 84, 10, 10, 98⟩,
  ⟨118, 96, 8, 12, 76⟩,
  ⟨118, 98, 6, 12, 86⟩,
  ⟨118, 100, 6, 12, 86⟩,
  ⟨118, 112, 8, 12, 88⟩,
  ⟨118, 114, 8, 12, 82⟩,
  ⟨118, 116, 8, 12, 82⟩,
  ⟨119, 1, 8, 8, 56⟩,
  ⟨119, 2, 8, 8, 56⟩,
  ⟨119, 4, 8, 6, 56⟩,
  ⟨119, 5, 8, 8, 90⟩,
  ⟨119, 16, 8, 6, 56⟩,
  ⟨119, 18, 8, 8, 90⟩,
  ⟨119, 20, 8, 8, 90⟩,
  ⟨119, 32, 8, 8, 56⟩,
  ⟨119, 33, 8, 10, 90⟩,
  ⟨119, 34, 8, 10, 90⟩,
  ⟨119, 36, 8, 8, 90⟩,
  ⟨119, 37, 8, 10, 110⟩,
  ⟨119, 48, 8, 8, 90⟩,
  ⟨119, 50, 8, 10, 110⟩,
  ⟨119, 52, 8, 10, 110⟩,
  ⟨119, 64, 8, 8, 56⟩,
  ⟨119, 65, 8, 10, 90⟩,
  ⟨119, 66, 8, 10, 90⟩,
  ⟨119, 68, 8, 8, 90⟩,
  ⟨119, 69, 8, 10, 110⟩,
  ⟨119, 80, 8, 8, 90⟩,
  ⟨119, 82, 8, 10, 110⟩,
  ⟨119, 84, 8, 10, 110⟩,
  ⟨119, 96, 8, 10, 90⟩,
  ⟨119, 97, 6, 12, 106⟩,
  ⟨119, 98, 6, 12, 106⟩,
  ⟨119, 100, 8, 10, 110⟩,
  ⟨119, 101, 6, 12, 110⟩,
  ⟨119, 112, 8, 10, 110⟩,
  ⟨119, 114, 6, 12, 110⟩,
  ⟨119, 116, 8, 12, 116⟩]

theorem erdos1011PriceS10A6L5StarRange117Keys : erdos1011PriceS10A6L5StarRange117Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange117Domain 117 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange117Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange117Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange117 {R J : Nat}
    (hR : 117 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange117Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange117Keys erdos1011PriceS10A6L5StarRange117Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange117
