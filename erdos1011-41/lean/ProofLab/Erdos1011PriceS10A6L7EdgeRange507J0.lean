import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange507J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 458))
def erdos1011PriceS10A6L7EdgeRange507J0Table : List Erdos1011PriceWitness := [
  ⟨507, 1, 4, 4, 44⟩,
  ⟨507, 2, 4, 2, 44⟩,
  ⟨507, 8, 4, 2, 44⟩,
  ⟨507, 9, 4, 4, 70⟩,
  ⟨507, 10, 4, 4, 70⟩,
  ⟨507, 16, 4, 4, 44⟩,
  ⟨507, 17, 4, 6, 70⟩,
  ⟨507, 18, 4, 4, 70⟩,
  ⟨507, 32, 4, 4, 44⟩,
  ⟨507, 33, 4, 6, 70⟩,
  ⟨507, 34, 4, 4, 70⟩,
  ⟨507, 40, 4, 4, 70⟩,
  ⟨507, 41, 4, 6, 90⟩,
  ⟨507, 42, 4, 6, 90⟩,
  ⟨507, 64, 4, 4, 44⟩,
  ⟨507, 66, 4, 4, 70⟩,
  ⟨507, 72, 4, 4, 70⟩,
  ⟨507, 74, 4, 6, 90⟩,
  ⟨507, 80, 4, 6, 70⟩,
  ⟨507, 82, 4, 6, 90⟩,
  ⟨507, 128, 4, 4, 44⟩,
  ⟨507, 129, 4, 6, 70⟩,
  ⟨507, 130, 4, 4, 70⟩,
  ⟨507, 136, 4, 4, 70⟩,
  ⟨507, 137, 4, 6, 90⟩,
  ⟨507, 138, 4, 6, 90⟩,
  ⟨507, 144, 4, 6, 70⟩,
  ⟨507, 145, 4, 8, 92⟩,
  ⟨507, 146, 4, 6, 90⟩,
  ⟨507, 160, 4, 6, 70⟩,
  ⟨507, 161, 4, 8, 92⟩,
  ⟨507, 162, 4, 6, 90⟩,
  ⟨507, 168, 4, 6, 90⟩,
  ⟨507, 169, 4, 8, 106⟩,
  ⟨507, 170, 4, 8, 106⟩,
  ⟨507, 192, 4, 6, 70⟩,
  ⟨507, 194, 4, 6, 90⟩,
  ⟨507, 200, 4, 6, 90⟩,
  ⟨507, 202, 4, 8, 106⟩,
  ⟨507, 208, 4, 8, 92⟩,
  ⟨507, 210, 4, 8, 106⟩,
  ⟨507, 256, 4, 4, 44⟩,
  ⟨507, 257, 4, 6, 70⟩,
  ⟨507, 258, 4, 4, 70⟩,
  ⟨507, 264, 4, 4, 70⟩,
  ⟨507, 265, 4, 6, 90⟩,
  ⟨507, 266, 4, 6, 90⟩,
  ⟨507, 272, 4, 6, 70⟩,
  ⟨507, 273, 4, 8, 92⟩,
  ⟨507, 274, 4, 6, 90⟩,
  ⟨507, 288, 4, 6, 70⟩,
  ⟨507, 289, 4, 8, 92⟩,
  ⟨507, 290, 4, 6, 90⟩,
  ⟨507, 296, 4, 6, 90⟩,
  ⟨507, 297, 4, 8, 106⟩,
  ⟨507, 298, 4, 8, 106⟩,
  ⟨507, 320, 4, 6, 70⟩,
  ⟨507, 322, 4, 6, 90⟩,
  ⟨507, 328, 4, 6, 90⟩,
  ⟨507, 330, 4, 8, 106⟩,
  ⟨507, 336, 4, 8, 92⟩,
  ⟨507, 338, 4, 8, 106⟩,
  ⟨507, 384, 4, 6, 70⟩,
  ⟨507, 385, 3, 8, 92⟩,
  ⟨507, 386, 4, 6, 90⟩,
  ⟨507, 392, 4, 6, 90⟩,
  ⟨507, 393, 3, 9, 104⟩,
  ⟨507, 394, 4, 8, 106⟩,
  ⟨507, 400, 3, 8, 92⟩,
  ⟨507, 401, 3, 10, 102⟩,
  ⟨507, 402, 3, 9, 104⟩,
  ⟨507, 416, 4, 8, 92⟩,
  ⟨507, 417, 3, 10, 104⟩,
  ⟨507, 418, 3, 8, 106⟩,
  ⟨507, 424, 3, 9, 106⟩,
  ⟨507, 425, 3, 10, 112⟩,
  ⟨507, 426, 3, 10, 116⟩,
  ⟨507, 448, 4, 8, 92⟩,
  ⟨507, 450, 3, 9, 106⟩,
  ⟨507, 456, 3, 8, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange507J0Keys : erdos1011PriceS10A6L7EdgeRange507J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange507J0Domain 507 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange507J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange507J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange507J0 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 458)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange507J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange507J0Keys erdos1011PriceS10A6L7EdgeRange507J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange507J0
