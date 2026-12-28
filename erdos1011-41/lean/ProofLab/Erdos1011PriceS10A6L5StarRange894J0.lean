import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange894J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 578))
def erdos1011PriceS10A6L5StarRange894J0Table : List Erdos1011PriceWitness := [
  ⟨894, 2, 4, 2, 44⟩,
  ⟨894, 4, 4, 4, 44⟩,
  ⟨894, 8, 4, 4, 44⟩,
  ⟨894, 10, 4, 4, 70⟩,
  ⟨894, 16, 4, 2, 44⟩,
  ⟨894, 18, 4, 4, 70⟩,
  ⟨894, 20, 4, 4, 70⟩,
  ⟨894, 32, 4, 4, 44⟩,
  ⟨894, 34, 4, 4, 70⟩,
  ⟨894, 36, 4, 6, 70⟩,
  ⟨894, 40, 4, 6, 70⟩,
  ⟨894, 42, 4, 6, 90⟩,
  ⟨894, 48, 4, 4, 70⟩,
  ⟨894, 50, 4, 6, 90⟩,
  ⟨894, 52, 4, 6, 90⟩,
  ⟨894, 64, 4, 4, 44⟩,
  ⟨894, 66, 4, 4, 70⟩,
  ⟨894, 68, 4, 6, 70⟩,
  ⟨894, 72, 4, 6, 70⟩,
  ⟨894, 74, 4, 6, 90⟩,
  ⟨894, 80, 4, 4, 70⟩,
  ⟨894, 82, 4, 6, 90⟩,
  ⟨894, 84, 4, 6, 90⟩,
  ⟨894, 96, 4, 6, 70⟩,
  ⟨894, 98, 4, 6, 90⟩,
  ⟨894, 100, 4, 8, 92⟩,
  ⟨894, 104, 4, 8, 92⟩,
  ⟨894, 106, 4, 8, 106⟩,
  ⟨894, 112, 4, 6, 90⟩,
  ⟨894, 114, 4, 8, 106⟩,
  ⟨894, 116, 4, 8, 106⟩,
  ⟨894, 256, 4, 4, 44⟩,
  ⟨894, 258, 4, 4, 70⟩,
  ⟨894, 260, 4, 6, 70⟩,
  ⟨894, 264, 4, 6, 70⟩,
  ⟨894, 266, 4, 6, 90⟩,
  ⟨894, 272, 4, 4, 70⟩,
  ⟨894, 274, 4, 6, 90⟩,
  ⟨894, 276, 4, 6, 90⟩,
  ⟨894, 288, 4, 6, 70⟩,
  ⟨894, 290, 4, 6, 90⟩,
  ⟨894, 292, 4, 8, 92⟩,
  ⟨894, 296, 4, 8, 92⟩,
  ⟨894, 298, 4, 8, 106⟩,
  ⟨894, 304, 4, 6, 90⟩,
  ⟨894, 306, 4, 8, 106⟩,
  ⟨894, 308, 4, 8, 106⟩,
  ⟨894, 320, 4, 6, 70⟩,
  ⟨894, 322, 4, 6, 90⟩,
  ⟨894, 324, 4, 8, 92⟩,
  ⟨894, 328, 4, 8, 92⟩,
  ⟨894, 330, 4, 8, 106⟩,
  ⟨894, 336, 4, 6, 90⟩,
  ⟨894, 338, 4, 8, 106⟩,
  ⟨894, 340, 4, 8, 106⟩,
  ⟨894, 352, 4, 8, 92⟩,
  ⟨894, 354, 3, 9, 106⟩,
  ⟨894, 356, 3, 10, 104⟩,
  ⟨894, 360, 3, 10, 104⟩,
  ⟨894, 362, 3, 10, 112⟩,
  ⟨894, 368, 3, 9, 106⟩,
  ⟨894, 370, 3, 10, 116⟩,
  ⟨894, 372, 3, 10, 112⟩,
  ⟨894, 512, 4, 4, 44⟩,
  ⟨894, 514, 4, 4, 70⟩,
  ⟨894, 516, 4, 6, 70⟩,
  ⟨894, 520, 4, 6, 70⟩,
  ⟨894, 522, 4, 6, 90⟩,
  ⟨894, 528, 4, 4, 70⟩,
  ⟨894, 530, 4, 6, 90⟩,
  ⟨894, 532, 4, 6, 90⟩,
  ⟨894, 544, 4, 6, 70⟩,
  ⟨894, 546, 4, 6, 90⟩,
  ⟨894, 548, 4, 8, 92⟩,
  ⟨894, 552, 4, 8, 92⟩,
  ⟨894, 554, 4, 8, 106⟩,
  ⟨894, 560, 4, 6, 90⟩,
  ⟨894, 562, 4, 8, 106⟩,
  ⟨894, 564, 4, 8, 106⟩,
  ⟨894, 576, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange894J0Keys : erdos1011PriceS10A6L5StarRange894J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange894J0Domain 894 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange894J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange894J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange894J0 {R J : Nat}
    (hR : 894 ≤ R ∧ R < 895) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 578)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange894J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange894J0Keys erdos1011PriceS10A6L5StarRange894J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange894J0
