import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange634Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange634Table : List Erdos1011PriceWitness := [
  ⟨634, 2, 8, 4, 52⟩,
  ⟨634, 8, 8, 6, 54⟩,
  ⟨634, 10, 8, 6, 86⟩,
  ⟨634, 16, 8, 6, 54⟩,
  ⟨634, 18, 8, 6, 86⟩,
  ⟨634, 32, 8, 8, 54⟩,
  ⟨634, 34, 8, 8, 86⟩,
  ⟨634, 40, 8, 8, 88⟩,
  ⟨634, 42, 8, 8, 106⟩,
  ⟨634, 48, 8, 8, 88⟩,
  ⟨634, 50, 8, 8, 106⟩,
  ⟨634, 64, 8, 8, 54⟩,
  ⟨634, 66, 8, 8, 86⟩,
  ⟨634, 72, 8, 8, 88⟩,
  ⟨634, 74, 8, 8, 106⟩,
  ⟨634, 80, 8, 8, 88⟩,
  ⟨634, 82, 8, 8, 106⟩,
  ⟨634, 96, 6, 10, 86⟩,
  ⟨634, 98, 6, 10, 102⟩,
  ⟨634, 104, 6, 10, 102⟩,
  ⟨634, 106, 6, 10, 108⟩,
  ⟨634, 112, 6, 10, 102⟩,
  ⟨634, 114, 6, 10, 108⟩,
  ⟨634, 512, 8, 8, 54⟩,
  ⟨634, 514, 8, 8, 86⟩,
  ⟨634, 520, 8, 8, 88⟩,
  ⟨634, 522, 8, 8, 106⟩,
  ⟨634, 528, 8, 8, 88⟩,
  ⟨634, 530, 8, 8, 106⟩,
  ⟨634, 544, 6, 10, 86⟩,
  ⟨634, 546, 6, 10, 102⟩,
  ⟨634, 552, 6, 10, 102⟩,
  ⟨634, 554, 6, 10, 108⟩,
  ⟨634, 560, 6, 10, 102⟩,
  ⟨634, 562, 6, 10, 108⟩,
  ⟨634, 576, 6, 10, 86⟩,
  ⟨634, 578, 6, 10, 102⟩,
  ⟨634, 584, 6, 10, 102⟩,
  ⟨634, 586, 6, 10, 108⟩,
  ⟨634, 592, 6, 10, 102⟩,
  ⟨634, 594, 6, 10, 108⟩,
  ⟨634, 608, 4, 12, 94⟩,
  ⟨634, 610, 4, 12, 100⟩,
  ⟨634, 616, 4, 12, 92⟩,
  ⟨634, 618, 4, 12, 90⟩,
  ⟨634, 624, 4, 12, 92⟩,
  ⟨634, 626, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange634Keys : erdos1011PriceS10A6L5StarRange634Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange634Domain 634 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange634Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange634Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange634 {R J : Nat}
    (hR : 634 ≤ R ∧ R < 635) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange634Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange634Keys erdos1011PriceS10A6L5StarRange634Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange634
