import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange507J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A6L5StarRange507J0Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 4, 4, 44⟩,
  ⟨507, 2, 4, 2, 44⟩,
  ⟨507, 8, 4, 2, 44⟩,
  ⟨507, 9, 4, 4, 70⟩,
  ⟨507, 10, 4, 4, 70⟩,
  ⟨507, 16, 4, 4, 44⟩,
  ⟨507, 18, 4, 4, 70⟩,
  ⟨507, 32, 4, 4, 44⟩,
  ⟨507, 33, 4, 6, 70⟩,
  ⟨507, 34, 4, 4, 70⟩,
  ⟨507, 40, 4, 4, 70⟩,
  ⟨507, 41, 4, 6, 90⟩,
  ⟨507, 42, 4, 6, 90⟩,
  ⟨507, 48, 4, 6, 70⟩,
  ⟨507, 50, 4, 6, 90⟩,
  ⟨507, 64, 4, 4, 44⟩,
  ⟨507, 65, 4, 6, 70⟩,
  ⟨507, 66, 4, 4, 70⟩,
  ⟨507, 72, 4, 4, 70⟩,
  ⟨507, 73, 4, 6, 90⟩,
  ⟨507, 74, 4, 6, 90⟩,
  ⟨507, 80, 4, 6, 70⟩,
  ⟨507, 82, 4, 6, 90⟩,
  ⟨507, 96, 4, 6, 70⟩,
  ⟨507, 97, 4, 8, 92⟩,
  ⟨507, 98, 4, 6, 90⟩,
  ⟨507, 104, 4, 6, 90⟩,
  ⟨507, 105, 4, 8, 106⟩,
  ⟨507, 106, 4, 8, 106⟩,
  ⟨507, 112, 4, 8, 92⟩,
  ⟨507, 114, 4, 8, 106⟩,
  ⟨507, 128, 4, 4, 44⟩,
  ⟨507, 129, 4, 6, 70⟩,
  ⟨507, 130, 4, 4, 70⟩,
  ⟨507, 136, 4, 4, 70⟩,
  ⟨507, 137, 4, 6, 90⟩,
  ⟨507, 138, 4, 6, 90⟩,
  ⟨507, 144, 4, 6, 70⟩,
  ⟨507, 146, 4, 6, 90⟩,
  ⟨507, 160, 4, 6, 70⟩,
  ⟨507, 161, 4, 8, 92⟩,
  ⟨507, 162, 4, 6, 90⟩,
  ⟨507, 168, 4, 6, 90⟩,
  ⟨507, 169, 4, 8, 106⟩,
  ⟨507, 170, 4, 8, 106⟩,
  ⟨507, 176, 4, 8, 92⟩,
  ⟨507, 178, 4, 8, 106⟩,
  ⟨507, 192, 4, 6, 70⟩,
  ⟨507, 193, 4, 8, 92⟩,
  ⟨507, 194, 4, 6, 90⟩,
  ⟨507, 200, 4, 6, 90⟩,
  ⟨507, 201, 4, 8, 106⟩,
  ⟨507, 202, 4, 8, 106⟩,
  ⟨507, 208, 4, 8, 92⟩,
  ⟨507, 210, 4, 8, 106⟩,
  ⟨507, 224, 4, 8, 92⟩,
  ⟨507, 225, 3, 10, 104⟩,
  ⟨507, 226, 3, 9, 106⟩,
  ⟨507, 232, 3, 9, 106⟩,
  ⟨507, 233, 3, 10, 112⟩,
  ⟨507, 234, 3, 10, 116⟩,
  ⟨507, 240, 3, 10, 104⟩,
  ⟨507, 242, 3, 10, 112⟩,
  ⟨507, 256, 4, 4, 44⟩,
  ⟨507, 257, 4, 6, 70⟩,
  ⟨507, 258, 4, 4, 70⟩,
  ⟨507, 264, 4, 4, 70⟩,
  ⟨507, 265, 4, 6, 90⟩,
  ⟨507, 266, 4, 6, 90⟩,
  ⟨507, 272, 4, 6, 70⟩,
  ⟨507, 274, 4, 6, 90⟩,
  ⟨507, 288, 4, 6, 70⟩,
  ⟨507, 289, 4, 8, 92⟩,
  ⟨507, 290, 4, 6, 90⟩,
  ⟨507, 296, 4, 6, 90⟩,
  ⟨507, 297, 4, 8, 106⟩,
  ⟨507, 298, 4, 8, 106⟩,
  ⟨507, 304, 4, 8, 92⟩,
  ⟨507, 306, 4, 8, 106⟩,
  ⟨507, 320, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange507J0Keys : erdos1011PriceS10A6L5StarRange507J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange507J0Domain 507 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange507J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange507J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange507J0 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange507J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange507J0Keys erdos1011PriceS10A6L5StarRange507J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange507J0
