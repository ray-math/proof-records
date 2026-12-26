import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange958J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 642))
def erdos1011PriceS10A6L5StarRange958J0Table : List Erdos1011PriceWitness := [
  ⟨958, 2, 4, 2, 44⟩,
  ⟨958, 4, 4, 4, 44⟩,
  ⟨958, 8, 4, 4, 44⟩,
  ⟨958, 10, 4, 4, 70⟩,
  ⟨958, 16, 4, 2, 44⟩,
  ⟨958, 18, 4, 4, 70⟩,
  ⟨958, 20, 4, 4, 70⟩,
  ⟨958, 32, 4, 4, 44⟩,
  ⟨958, 34, 4, 4, 70⟩,
  ⟨958, 36, 4, 6, 70⟩,
  ⟨958, 40, 4, 6, 70⟩,
  ⟨958, 42, 4, 6, 90⟩,
  ⟨958, 48, 4, 4, 70⟩,
  ⟨958, 50, 4, 6, 90⟩,
  ⟨958, 52, 4, 6, 90⟩,
  ⟨958, 128, 4, 4, 44⟩,
  ⟨958, 130, 4, 4, 70⟩,
  ⟨958, 132, 4, 6, 70⟩,
  ⟨958, 136, 4, 6, 70⟩,
  ⟨958, 138, 4, 6, 90⟩,
  ⟨958, 144, 4, 4, 70⟩,
  ⟨958, 146, 4, 6, 90⟩,
  ⟨958, 148, 4, 6, 90⟩,
  ⟨958, 160, 4, 6, 70⟩,
  ⟨958, 162, 4, 6, 90⟩,
  ⟨958, 164, 4, 8, 92⟩,
  ⟨958, 168, 4, 8, 92⟩,
  ⟨958, 170, 4, 8, 106⟩,
  ⟨958, 176, 4, 6, 90⟩,
  ⟨958, 178, 4, 8, 106⟩,
  ⟨958, 180, 4, 8, 106⟩,
  ⟨958, 256, 4, 4, 44⟩,
  ⟨958, 258, 4, 4, 70⟩,
  ⟨958, 260, 4, 6, 70⟩,
  ⟨958, 264, 4, 6, 70⟩,
  ⟨958, 266, 4, 6, 90⟩,
  ⟨958, 272, 4, 4, 70⟩,
  ⟨958, 274, 4, 6, 90⟩,
  ⟨958, 276, 4, 6, 90⟩,
  ⟨958, 288, 4, 6, 70⟩,
  ⟨958, 290, 4, 6, 90⟩,
  ⟨958, 292, 4, 8, 92⟩,
  ⟨958, 296, 4, 8, 92⟩,
  ⟨958, 298, 4, 8, 106⟩,
  ⟨958, 304, 4, 6, 90⟩,
  ⟨958, 306, 4, 8, 106⟩,
  ⟨958, 308, 4, 8, 106⟩,
  ⟨958, 384, 4, 6, 70⟩,
  ⟨958, 386, 4, 6, 90⟩,
  ⟨958, 388, 4, 8, 92⟩,
  ⟨958, 392, 4, 8, 92⟩,
  ⟨958, 394, 4, 8, 106⟩,
  ⟨958, 400, 4, 6, 90⟩,
  ⟨958, 402, 4, 8, 106⟩,
  ⟨958, 404, 4, 8, 106⟩,
  ⟨958, 416, 4, 8, 92⟩,
  ⟨958, 418, 3, 9, 106⟩,
  ⟨958, 420, 3, 10, 104⟩,
  ⟨958, 424, 3, 10, 104⟩,
  ⟨958, 426, 3, 10, 112⟩,
  ⟨958, 432, 3, 9, 106⟩,
  ⟨958, 434, 3, 10, 116⟩,
  ⟨958, 436, 3, 10, 112⟩,
  ⟨958, 512, 4, 4, 44⟩,
  ⟨958, 514, 4, 4, 70⟩,
  ⟨958, 516, 4, 6, 70⟩,
  ⟨958, 520, 4, 6, 70⟩,
  ⟨958, 522, 4, 6, 90⟩,
  ⟨958, 528, 4, 4, 70⟩,
  ⟨958, 530, 4, 6, 90⟩,
  ⟨958, 532, 4, 6, 90⟩,
  ⟨958, 544, 4, 6, 70⟩,
  ⟨958, 546, 4, 6, 90⟩,
  ⟨958, 548, 4, 8, 92⟩,
  ⟨958, 552, 4, 8, 92⟩,
  ⟨958, 554, 4, 8, 106⟩,
  ⟨958, 560, 4, 6, 90⟩,
  ⟨958, 562, 4, 8, 106⟩,
  ⟨958, 564, 4, 8, 106⟩,
  ⟨958, 640, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange958J0Keys : erdos1011PriceS10A6L5StarRange958J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange958J0Domain 958 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange958J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange958J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange958J0 {R J : Nat}
    (hR : 958 ≤ R ∧ R < 959) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 642)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange958J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange958J0Keys erdos1011PriceS10A6L5StarRange958J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange958J0
