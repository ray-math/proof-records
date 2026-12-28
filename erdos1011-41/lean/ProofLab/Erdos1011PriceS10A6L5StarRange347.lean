import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange347Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange347Table : List Erdos1011PriceWitness := [
  ⟨347, 1, 8, 8, 56⟩,
  ⟨347, 2, 8, 6, 56⟩,
  ⟨347, 8, 8, 6, 56⟩,
  ⟨347, 9, 8, 8, 90⟩,
  ⟨347, 10, 8, 8, 90⟩,
  ⟨347, 16, 8, 8, 56⟩,
  ⟨347, 18, 8, 8, 90⟩,
  ⟨347, 64, 8, 8, 56⟩,
  ⟨347, 65, 8, 10, 90⟩,
  ⟨347, 66, 8, 8, 90⟩,
  ⟨347, 72, 8, 8, 90⟩,
  ⟨347, 73, 8, 10, 110⟩,
  ⟨347, 74, 8, 10, 110⟩,
  ⟨347, 80, 8, 10, 90⟩,
  ⟨347, 82, 8, 10, 110⟩,
  ⟨347, 256, 8, 8, 56⟩,
  ⟨347, 257, 8, 10, 90⟩,
  ⟨347, 258, 8, 8, 90⟩,
  ⟨347, 264, 8, 8, 90⟩,
  ⟨347, 265, 8, 10, 110⟩,
  ⟨347, 266, 8, 10, 110⟩,
  ⟨347, 272, 8, 10, 90⟩,
  ⟨347, 274, 8, 10, 110⟩,
  ⟨347, 320, 8, 10, 90⟩,
  ⟨347, 321, 6, 12, 106⟩,
  ⟨347, 322, 8, 10, 110⟩,
  ⟨347, 328, 8, 10, 110⟩,
  ⟨347, 329, 6, 12, 110⟩,
  ⟨347, 330, 8, 12, 116⟩,
  ⟨347, 336, 6, 12, 106⟩,
  ⟨347, 338, 6, 12, 110⟩,
  ⟨348, 4, 10, 8, 50⟩,
  ⟨348, 8, 10, 10, 50⟩,
  ⟨348, 16, 10, 8, 50⟩,
  ⟨348, 20, 8, 10, 80⟩,
  ⟨348, 64, 10, 10, 50⟩,
  ⟨348, 68, 8, 10, 80⟩,
  ⟨348, 72, 8, 10, 80⟩,
  ⟨348, 80, 8, 10, 80⟩,
  ⟨348, 84, 8, 10, 92⟩,
  ⟨348, 256, 10, 10, 50⟩,
  ⟨348, 260, 8, 10, 80⟩,
  ⟨348, 264, 8, 10, 80⟩,
  ⟨348, 272, 8, 10, 80⟩,
  ⟨348, 276, 8, 10, 92⟩,
  ⟨348, 320, 8, 10, 80⟩,
  ⟨348, 324, 8, 12, 90⟩,
  ⟨348, 328, 8, 12, 88⟩,
  ⟨348, 336, 8, 12, 90⟩,
  ⟨348, 340, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange347Keys : erdos1011PriceS10A6L5StarRange347Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange347Domain 347 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange347Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange347Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange347 {R J : Nat}
    (hR : 347 ≤ R ∧ R < 349) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange347Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange347Keys erdos1011PriceS10A6L5StarRange347Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange347
