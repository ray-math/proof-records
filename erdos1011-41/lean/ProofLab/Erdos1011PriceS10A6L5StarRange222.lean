import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange222Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange222Table : List Erdos1011PriceWitness := [
  ⟨222, 2, 8, 6, 56⟩,
  ⟨222, 4, 8, 8, 56⟩,
  ⟨222, 8, 8, 8, 56⟩,
  ⟨222, 10, 8, 8, 90⟩,
  ⟨222, 16, 8, 6, 56⟩,
  ⟨222, 18, 8, 8, 90⟩,
  ⟨222, 20, 8, 8, 90⟩,
  ⟨222, 64, 8, 8, 56⟩,
  ⟨222, 66, 8, 8, 90⟩,
  ⟨222, 68, 8, 10, 90⟩,
  ⟨222, 72, 8, 10, 90⟩,
  ⟨222, 74, 8, 10, 110⟩,
  ⟨222, 80, 8, 8, 90⟩,
  ⟨222, 82, 8, 10, 110⟩,
  ⟨222, 84, 8, 10, 110⟩,
  ⟨222, 128, 8, 8, 56⟩,
  ⟨222, 130, 8, 8, 90⟩,
  ⟨222, 132, 8, 10, 90⟩,
  ⟨222, 136, 8, 10, 90⟩,
  ⟨222, 138, 8, 10, 110⟩,
  ⟨222, 144, 8, 8, 90⟩,
  ⟨222, 146, 8, 10, 110⟩,
  ⟨222, 148, 8, 10, 110⟩,
  ⟨222, 192, 8, 10, 90⟩,
  ⟨222, 194, 8, 10, 110⟩,
  ⟨222, 196, 6, 12, 106⟩,
  ⟨222, 200, 6, 12, 106⟩,
  ⟨222, 202, 6, 12, 110⟩,
  ⟨222, 208, 8, 10, 110⟩,
  ⟨222, 210, 8, 12, 116⟩,
  ⟨222, 212, 6, 12, 110⟩,
  ⟨223, 1, 6, 6, 56⟩,
  ⟨223, 2, 6, 6, 56⟩,
  ⟨223, 4, 6, 6, 56⟩,
  ⟨223, 5, 6, 8, 88⟩,
  ⟨223, 8, 6, 6, 56⟩,
  ⟨223, 9, 6, 8, 88⟩,
  ⟨223, 10, 6, 8, 88⟩,
  ⟨223, 16, 6, 6, 56⟩,
  ⟨223, 18, 6, 8, 88⟩,
  ⟨223, 20, 6, 8, 88⟩,
  ⟨223, 64, 6, 6, 56⟩,
  ⟨223, 65, 6, 8, 88⟩,
  ⟨223, 66, 6, 8, 88⟩,
  ⟨223, 68, 6, 8, 88⟩,
  ⟨223, 69, 6, 10, 112⟩,
  ⟨223, 72, 6, 8, 88⟩,
  ⟨223, 73, 6, 10, 112⟩,
  ⟨223, 74, 6, 10, 112⟩,
  ⟨223, 80, 6, 8, 88⟩,
  ⟨223, 82, 6, 10, 112⟩,
  ⟨223, 84, 6, 10, 112⟩,
  ⟨223, 128, 6, 6, 56⟩,
  ⟨223, 129, 6, 8, 88⟩,
  ⟨223, 130, 6, 8, 88⟩,
  ⟨223, 132, 6, 8, 88⟩,
  ⟨223, 133, 6, 10, 112⟩,
  ⟨223, 136, 6, 8, 88⟩,
  ⟨223, 137, 6, 10, 112⟩,
  ⟨223, 138, 6, 10, 112⟩,
  ⟨223, 144, 6, 8, 88⟩,
  ⟨223, 146, 6, 10, 112⟩,
  ⟨223, 148, 6, 10, 112⟩,
  ⟨223, 192, 6, 8, 88⟩,
  ⟨223, 193, 6, 10, 112⟩,
  ⟨223, 194, 6, 10, 112⟩,
  ⟨223, 196, 6, 10, 112⟩,
  ⟨223, 197, 5, 12, 126⟩,
  ⟨223, 200, 6, 10, 112⟩,
  ⟨223, 201, 5, 12, 126⟩,
  ⟨223, 202, 5, 12, 126⟩,
  ⟨223, 208, 6, 10, 112⟩,
  ⟨223, 210, 5, 12, 126⟩,
  ⟨223, 212, 5, 12, 126⟩]

theorem erdos1011PriceS10A6L5StarRange222Keys : erdos1011PriceS10A6L5StarRange222Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange222Domain 222 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange222Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange222Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange222 {R J : Nat}
    (hR : 222 ≤ R ∧ R < 224) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange222Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange222Keys erdos1011PriceS10A6L5StarRange222Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange222
