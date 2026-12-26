import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange574Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange574Table : List Erdos1011PriceWitness := [
  ⟨574, 2, 8, 6, 56⟩,
  ⟨574, 4, 8, 8, 56⟩,
  ⟨574, 8, 8, 8, 56⟩,
  ⟨574, 10, 8, 8, 90⟩,
  ⟨574, 16, 8, 6, 56⟩,
  ⟨574, 18, 8, 8, 90⟩,
  ⟨574, 20, 8, 8, 90⟩,
  ⟨574, 32, 8, 8, 56⟩,
  ⟨574, 34, 8, 8, 90⟩,
  ⟨574, 36, 8, 10, 90⟩,
  ⟨574, 40, 8, 10, 90⟩,
  ⟨574, 42, 8, 10, 110⟩,
  ⟨574, 48, 8, 8, 90⟩,
  ⟨574, 50, 8, 10, 110⟩,
  ⟨574, 52, 8, 10, 110⟩,
  ⟨574, 512, 8, 8, 56⟩,
  ⟨574, 514, 8, 8, 90⟩,
  ⟨574, 516, 8, 10, 90⟩,
  ⟨574, 520, 8, 10, 90⟩,
  ⟨574, 522, 8, 10, 110⟩,
  ⟨574, 528, 8, 8, 90⟩,
  ⟨574, 530, 8, 10, 110⟩,
  ⟨574, 532, 8, 10, 110⟩,
  ⟨574, 544, 8, 10, 90⟩,
  ⟨574, 546, 8, 10, 110⟩,
  ⟨574, 548, 6, 12, 106⟩,
  ⟨574, 552, 6, 12, 106⟩,
  ⟨574, 554, 6, 12, 110⟩,
  ⟨574, 560, 8, 10, 110⟩,
  ⟨574, 562, 8, 12, 116⟩,
  ⟨574, 564, 6, 12, 110⟩,
  ⟨575, 1, 6, 6, 56⟩,
  ⟨575, 2, 6, 6, 56⟩,
  ⟨575, 4, 6, 6, 56⟩,
  ⟨575, 5, 6, 8, 88⟩,
  ⟨575, 8, 6, 6, 56⟩,
  ⟨575, 9, 6, 8, 88⟩,
  ⟨575, 10, 6, 8, 88⟩,
  ⟨575, 16, 6, 6, 56⟩,
  ⟨575, 18, 6, 8, 88⟩,
  ⟨575, 20, 6, 8, 88⟩,
  ⟨575, 32, 6, 6, 56⟩,
  ⟨575, 33, 6, 8, 88⟩,
  ⟨575, 34, 6, 8, 88⟩,
  ⟨575, 36, 6, 8, 88⟩,
  ⟨575, 37, 6, 10, 112⟩,
  ⟨575, 40, 6, 8, 88⟩,
  ⟨575, 41, 6, 10, 112⟩,
  ⟨575, 42, 6, 10, 112⟩,
  ⟨575, 48, 6, 8, 88⟩,
  ⟨575, 50, 6, 10, 112⟩,
  ⟨575, 52, 6, 10, 112⟩,
  ⟨575, 512, 6, 6, 56⟩,
  ⟨575, 513, 6, 8, 88⟩,
  ⟨575, 514, 6, 8, 88⟩,
  ⟨575, 516, 6, 8, 88⟩,
  ⟨575, 517, 6, 10, 112⟩,
  ⟨575, 520, 6, 8, 88⟩,
  ⟨575, 521, 6, 10, 112⟩,
  ⟨575, 522, 6, 10, 112⟩,
  ⟨575, 528, 6, 8, 88⟩,
  ⟨575, 530, 6, 10, 112⟩,
  ⟨575, 532, 6, 10, 112⟩,
  ⟨575, 544, 6, 8, 88⟩,
  ⟨575, 545, 6, 10, 112⟩,
  ⟨575, 546, 6, 10, 112⟩,
  ⟨575, 548, 6, 10, 112⟩,
  ⟨575, 549, 5, 12, 126⟩,
  ⟨575, 552, 6, 10, 112⟩,
  ⟨575, 553, 5, 12, 126⟩,
  ⟨575, 554, 5, 12, 126⟩,
  ⟨575, 560, 6, 10, 112⟩,
  ⟨575, 562, 5, 12, 126⟩,
  ⟨575, 564, 5, 12, 126⟩,
  ⟨576, 64, 10, 12, 32⟩,
  ⟨576, 512, 10, 12, 32⟩,
  ⟨576, 576, 0, 12, 24⟩]

theorem erdos1011PriceS10A6L5StarRange574Keys : erdos1011PriceS10A6L5StarRange574Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange574Domain 574 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange574Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange574Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange574 {R J : Nat}
    (hR : 574 ≤ R ∧ R < 577) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange574Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange574Keys erdos1011PriceS10A6L5StarRange574Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange574
