import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange566Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 10, 8, 54⟩,
  ⟨566, 4, 10, 8, 54⟩,
  ⟨566, 16, 10, 6, 52⟩,
  ⟨566, 18, 10, 8, 84⟩,
  ⟨566, 20, 10, 8, 84⟩,
  ⟨566, 32, 10, 10, 54⟩,
  ⟨566, 34, 10, 10, 86⟩,
  ⟨566, 36, 10, 10, 86⟩,
  ⟨566, 48, 10, 10, 84⟩,
  ⟨566, 50, 10, 10, 98⟩,
  ⟨566, 52, 10, 10, 98⟩,
  ⟨566, 512, 10, 10, 54⟩,
  ⟨566, 514, 10, 10, 86⟩,
  ⟨566, 516, 10, 10, 86⟩,
  ⟨566, 528, 10, 10, 84⟩,
  ⟨566, 530, 10, 10, 98⟩,
  ⟨566, 532, 10, 10, 98⟩,
  ⟨566, 544, 8, 12, 76⟩,
  ⟨566, 546, 6, 12, 86⟩,
  ⟨566, 548, 6, 12, 86⟩,
  ⟨566, 560, 8, 12, 88⟩,
  ⟨566, 562, 8, 12, 82⟩,
  ⟨566, 564, 8, 12, 82⟩,
  ⟨567, 1, 8, 8, 56⟩,
  ⟨567, 2, 8, 8, 56⟩,
  ⟨567, 4, 8, 6, 56⟩,
  ⟨567, 5, 8, 8, 90⟩,
  ⟨567, 16, 8, 6, 56⟩,
  ⟨567, 18, 8, 8, 90⟩,
  ⟨567, 20, 8, 8, 90⟩,
  ⟨567, 32, 8, 8, 56⟩,
  ⟨567, 33, 8, 10, 90⟩,
  ⟨567, 34, 8, 10, 90⟩,
  ⟨567, 36, 8, 8, 90⟩,
  ⟨567, 37, 8, 10, 110⟩,
  ⟨567, 48, 8, 8, 90⟩,
  ⟨567, 50, 8, 10, 110⟩,
  ⟨567, 52, 8, 10, 110⟩,
  ⟨567, 512, 8, 8, 56⟩,
  ⟨567, 513, 8, 10, 90⟩,
  ⟨567, 514, 8, 10, 90⟩,
  ⟨567, 516, 8, 8, 90⟩,
  ⟨567, 517, 8, 10, 110⟩,
  ⟨567, 528, 8, 8, 90⟩,
  ⟨567, 530, 8, 10, 110⟩,
  ⟨567, 532, 8, 10, 110⟩,
  ⟨567, 544, 8, 10, 90⟩,
  ⟨567, 545, 6, 12, 106⟩,
  ⟨567, 546, 6, 12, 106⟩,
  ⟨567, 548, 8, 10, 110⟩,
  ⟨567, 549, 6, 12, 110⟩,
  ⟨567, 560, 8, 10, 110⟩,
  ⟨567, 562, 6, 12, 110⟩,
  ⟨567, 564, 8, 12, 116⟩,
  ⟨568, 8, 10, 10, 44⟩,
  ⟨568, 16, 10, 10, 44⟩,
  ⟨568, 32, 10, 10, 44⟩,
  ⟨568, 40, 10, 12, 66⟩,
  ⟨568, 48, 10, 12, 66⟩,
  ⟨568, 512, 10, 10, 44⟩,
  ⟨568, 520, 10, 12, 66⟩,
  ⟨568, 528, 10, 12, 66⟩,
  ⟨568, 544, 8, 12, 64⟩,
  ⟨568, 552, 8, 12, 64⟩,
  ⟨568, 560, 8, 12, 64⟩]

theorem erdos1011PriceS10A6L5StarRange566Keys : erdos1011PriceS10A6L5StarRange566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange566Domain 566 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 569) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange566Keys erdos1011PriceS10A6L5StarRange566Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange566
