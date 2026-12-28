import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange893J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 577))
def erdos1011PriceS10A6L5StarRange893J0Table : List Erdos1011PriceWitness := [
  ⟨893, 1, 4, 2, 44⟩,
  ⟨893, 4, 4, 2, 44⟩,
  ⟨893, 5, 4, 4, 70⟩,
  ⟨893, 8, 4, 4, 44⟩,
  ⟨893, 9, 4, 4, 70⟩,
  ⟨893, 16, 4, 4, 44⟩,
  ⟨893, 20, 4, 4, 70⟩,
  ⟨893, 32, 4, 4, 44⟩,
  ⟨893, 33, 4, 4, 70⟩,
  ⟨893, 36, 4, 4, 70⟩,
  ⟨893, 37, 4, 6, 90⟩,
  ⟨893, 40, 4, 6, 70⟩,
  ⟨893, 41, 4, 6, 90⟩,
  ⟨893, 48, 4, 6, 70⟩,
  ⟨893, 52, 4, 6, 90⟩,
  ⟨893, 64, 4, 4, 44⟩,
  ⟨893, 65, 4, 4, 70⟩,
  ⟨893, 68, 4, 4, 70⟩,
  ⟨893, 69, 4, 6, 90⟩,
  ⟨893, 72, 4, 6, 70⟩,
  ⟨893, 73, 4, 6, 90⟩,
  ⟨893, 80, 4, 6, 70⟩,
  ⟨893, 84, 4, 6, 90⟩,
  ⟨893, 96, 4, 6, 70⟩,
  ⟨893, 97, 4, 6, 90⟩,
  ⟨893, 100, 4, 6, 90⟩,
  ⟨893, 101, 4, 8, 106⟩,
  ⟨893, 104, 4, 8, 92⟩,
  ⟨893, 105, 4, 8, 106⟩,
  ⟨893, 112, 4, 8, 92⟩,
  ⟨893, 116, 4, 8, 106⟩,
  ⟨893, 256, 4, 4, 44⟩,
  ⟨893, 257, 4, 4, 70⟩,
  ⟨893, 260, 4, 4, 70⟩,
  ⟨893, 261, 4, 6, 90⟩,
  ⟨893, 264, 4, 6, 70⟩,
  ⟨893, 265, 4, 6, 90⟩,
  ⟨893, 272, 4, 6, 70⟩,
  ⟨893, 276, 4, 6, 90⟩,
  ⟨893, 288, 4, 6, 70⟩,
  ⟨893, 289, 4, 6, 90⟩,
  ⟨893, 292, 4, 6, 90⟩,
  ⟨893, 293, 4, 8, 106⟩,
  ⟨893, 296, 4, 8, 92⟩,
  ⟨893, 297, 4, 8, 106⟩,
  ⟨893, 304, 4, 8, 92⟩,
  ⟨893, 308, 4, 8, 106⟩,
  ⟨893, 320, 4, 6, 70⟩,
  ⟨893, 321, 4, 6, 90⟩,
  ⟨893, 324, 4, 6, 90⟩,
  ⟨893, 325, 4, 8, 106⟩,
  ⟨893, 328, 4, 8, 92⟩,
  ⟨893, 329, 4, 8, 106⟩,
  ⟨893, 336, 4, 8, 92⟩,
  ⟨893, 340, 4, 8, 106⟩,
  ⟨893, 352, 4, 8, 92⟩,
  ⟨893, 353, 3, 9, 106⟩,
  ⟨893, 356, 3, 9, 106⟩,
  ⟨893, 357, 3, 10, 116⟩,
  ⟨893, 360, 3, 10, 104⟩,
  ⟨893, 361, 3, 10, 112⟩,
  ⟨893, 368, 3, 10, 104⟩,
  ⟨893, 372, 3, 10, 112⟩,
  ⟨893, 512, 4, 4, 44⟩,
  ⟨893, 513, 4, 4, 70⟩,
  ⟨893, 516, 4, 4, 70⟩,
  ⟨893, 517, 4, 6, 90⟩,
  ⟨893, 520, 4, 6, 70⟩,
  ⟨893, 521, 4, 6, 90⟩,
  ⟨893, 528, 4, 6, 70⟩,
  ⟨893, 532, 4, 6, 90⟩,
  ⟨893, 544, 4, 6, 70⟩,
  ⟨893, 545, 4, 6, 90⟩,
  ⟨893, 548, 4, 6, 90⟩,
  ⟨893, 549, 4, 8, 106⟩,
  ⟨893, 552, 4, 8, 92⟩,
  ⟨893, 553, 4, 8, 106⟩,
  ⟨893, 560, 4, 8, 92⟩,
  ⟨893, 564, 4, 8, 106⟩,
  ⟨893, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange893J0Keys : erdos1011PriceS10A6L5StarRange893J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange893J0Domain 893 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange893J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange893J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange893J0 {R J : Nat}
    (hR : 893 ≤ R ∧ R < 894) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 577)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange893J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange893J0Keys erdos1011PriceS10A6L5StarRange893J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange893J0
