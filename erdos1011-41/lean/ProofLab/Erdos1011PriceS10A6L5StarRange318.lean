import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange318Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange318Table : List Erdos1011PriceWitness := [
  ⟨318, 2, 8, 6, 56⟩,
  ⟨318, 4, 8, 8, 56⟩,
  ⟨318, 8, 8, 8, 56⟩,
  ⟨318, 10, 8, 8, 90⟩,
  ⟨318, 16, 8, 6, 56⟩,
  ⟨318, 18, 8, 8, 90⟩,
  ⟨318, 20, 8, 8, 90⟩,
  ⟨318, 32, 8, 8, 56⟩,
  ⟨318, 34, 8, 8, 90⟩,
  ⟨318, 36, 8, 10, 90⟩,
  ⟨318, 40, 8, 10, 90⟩,
  ⟨318, 42, 8, 10, 110⟩,
  ⟨318, 48, 8, 8, 90⟩,
  ⟨318, 50, 8, 10, 110⟩,
  ⟨318, 52, 8, 10, 110⟩,
  ⟨318, 256, 8, 8, 56⟩,
  ⟨318, 258, 8, 8, 90⟩,
  ⟨318, 260, 8, 10, 90⟩,
  ⟨318, 264, 8, 10, 90⟩,
  ⟨318, 266, 8, 10, 110⟩,
  ⟨318, 272, 8, 8, 90⟩,
  ⟨318, 274, 8, 10, 110⟩,
  ⟨318, 276, 8, 10, 110⟩,
  ⟨318, 288, 8, 10, 90⟩,
  ⟨318, 290, 8, 10, 110⟩,
  ⟨318, 292, 6, 12, 106⟩,
  ⟨318, 296, 6, 12, 106⟩,
  ⟨318, 298, 6, 12, 110⟩,
  ⟨318, 304, 8, 10, 110⟩,
  ⟨318, 306, 8, 12, 116⟩,
  ⟨318, 308, 6, 12, 110⟩,
  ⟨319, 1, 6, 6, 56⟩,
  ⟨319, 2, 6, 6, 56⟩,
  ⟨319, 4, 6, 6, 56⟩,
  ⟨319, 5, 6, 8, 88⟩,
  ⟨319, 8, 6, 6, 56⟩,
  ⟨319, 9, 6, 8, 88⟩,
  ⟨319, 10, 6, 8, 88⟩,
  ⟨319, 16, 6, 6, 56⟩,
  ⟨319, 18, 6, 8, 88⟩,
  ⟨319, 20, 6, 8, 88⟩,
  ⟨319, 32, 6, 6, 56⟩,
  ⟨319, 33, 6, 8, 88⟩,
  ⟨319, 34, 6, 8, 88⟩,
  ⟨319, 36, 6, 8, 88⟩,
  ⟨319, 37, 6, 10, 112⟩,
  ⟨319, 40, 6, 8, 88⟩,
  ⟨319, 41, 6, 10, 112⟩,
  ⟨319, 42, 6, 10, 112⟩,
  ⟨319, 48, 6, 8, 88⟩,
  ⟨319, 50, 6, 10, 112⟩,
  ⟨319, 52, 6, 10, 112⟩,
  ⟨319, 256, 6, 6, 56⟩,
  ⟨319, 257, 6, 8, 88⟩,
  ⟨319, 258, 6, 8, 88⟩,
  ⟨319, 260, 6, 8, 88⟩,
  ⟨319, 261, 6, 10, 112⟩,
  ⟨319, 264, 6, 8, 88⟩,
  ⟨319, 265, 6, 10, 112⟩,
  ⟨319, 266, 6, 10, 112⟩,
  ⟨319, 272, 6, 8, 88⟩,
  ⟨319, 274, 6, 10, 112⟩,
  ⟨319, 276, 6, 10, 112⟩,
  ⟨319, 288, 6, 8, 88⟩,
  ⟨319, 289, 6, 10, 112⟩,
  ⟨319, 290, 6, 10, 112⟩,
  ⟨319, 292, 6, 10, 112⟩,
  ⟨319, 293, 5, 12, 126⟩,
  ⟨319, 296, 6, 10, 112⟩,
  ⟨319, 297, 5, 12, 126⟩,
  ⟨319, 298, 5, 12, 126⟩,
  ⟨319, 304, 6, 10, 112⟩,
  ⟨319, 306, 5, 12, 126⟩,
  ⟨319, 308, 5, 12, 126⟩,
  ⟨320, 64, 10, 12, 32⟩,
  ⟨320, 256, 10, 12, 32⟩,
  ⟨320, 320, 0, 12, 24⟩]

theorem erdos1011PriceS10A6L5StarRange318Keys : erdos1011PriceS10A6L5StarRange318Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange318Domain 318 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange318Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange318Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange318 {R J : Nat}
    (hR : 318 ≤ R ∧ R < 321) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange318Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange318Keys erdos1011PriceS10A6L5StarRange318Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange318
