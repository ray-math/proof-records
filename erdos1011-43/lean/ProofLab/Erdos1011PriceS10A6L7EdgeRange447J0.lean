import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange447J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS10A6L7EdgeRange447J0Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 4, 2, 44⟩,
  ⟨447, 2, 4, 4, 44⟩,
  ⟨447, 4, 4, 4, 44⟩,
  ⟨447, 5, 4, 4, 70⟩,
  ⟨447, 8, 4, 4, 44⟩,
  ⟨447, 9, 4, 4, 70⟩,
  ⟨447, 10, 4, 6, 70⟩,
  ⟨447, 16, 4, 4, 44⟩,
  ⟨447, 17, 4, 4, 70⟩,
  ⟨447, 18, 4, 6, 70⟩,
  ⟨447, 20, 4, 6, 70⟩,
  ⟨447, 21, 4, 6, 90⟩,
  ⟨447, 32, 4, 2, 44⟩,
  ⟨447, 33, 4, 4, 70⟩,
  ⟨447, 34, 4, 4, 70⟩,
  ⟨447, 36, 4, 4, 70⟩,
  ⟨447, 37, 4, 6, 90⟩,
  ⟨447, 40, 4, 4, 70⟩,
  ⟨447, 41, 4, 6, 90⟩,
  ⟨447, 42, 4, 6, 90⟩,
  ⟨447, 128, 4, 4, 44⟩,
  ⟨447, 129, 4, 4, 70⟩,
  ⟨447, 130, 4, 6, 70⟩,
  ⟨447, 132, 4, 6, 70⟩,
  ⟨447, 133, 4, 6, 90⟩,
  ⟨447, 136, 4, 6, 70⟩,
  ⟨447, 137, 4, 6, 90⟩,
  ⟨447, 138, 4, 8, 92⟩,
  ⟨447, 144, 4, 6, 70⟩,
  ⟨447, 145, 4, 6, 90⟩,
  ⟨447, 146, 4, 8, 92⟩,
  ⟨447, 148, 4, 8, 92⟩,
  ⟨447, 149, 4, 8, 106⟩,
  ⟨447, 160, 4, 4, 70⟩,
  ⟨447, 161, 4, 6, 90⟩,
  ⟨447, 162, 4, 6, 90⟩,
  ⟨447, 164, 4, 6, 90⟩,
  ⟨447, 165, 4, 8, 106⟩,
  ⟨447, 168, 4, 6, 90⟩,
  ⟨447, 169, 4, 8, 106⟩,
  ⟨447, 170, 4, 8, 106⟩,
  ⟨447, 256, 4, 4, 44⟩,
  ⟨447, 257, 4, 4, 70⟩,
  ⟨447, 258, 4, 6, 70⟩,
  ⟨447, 260, 4, 6, 70⟩,
  ⟨447, 261, 4, 6, 90⟩,
  ⟨447, 264, 4, 6, 70⟩,
  ⟨447, 265, 4, 6, 90⟩,
  ⟨447, 266, 4, 8, 92⟩,
  ⟨447, 272, 4, 6, 70⟩,
  ⟨447, 273, 4, 6, 90⟩,
  ⟨447, 274, 4, 8, 92⟩,
  ⟨447, 276, 4, 8, 92⟩,
  ⟨447, 277, 4, 8, 106⟩,
  ⟨447, 288, 4, 4, 70⟩,
  ⟨447, 289, 4, 6, 90⟩,
  ⟨447, 290, 4, 6, 90⟩,
  ⟨447, 292, 4, 6, 90⟩,
  ⟨447, 293, 4, 8, 106⟩,
  ⟨447, 296, 4, 6, 90⟩,
  ⟨447, 297, 4, 8, 106⟩,
  ⟨447, 298, 4, 8, 106⟩,
  ⟨447, 384, 4, 6, 70⟩,
  ⟨447, 385, 4, 6, 90⟩,
  ⟨447, 386, 3, 8, 92⟩,
  ⟨447, 388, 4, 8, 92⟩,
  ⟨447, 389, 3, 9, 106⟩,
  ⟨447, 392, 4, 8, 92⟩,
  ⟨447, 393, 3, 8, 106⟩,
  ⟨447, 394, 3, 10, 104⟩,
  ⟨447, 400, 3, 8, 92⟩,
  ⟨447, 401, 3, 9, 104⟩,
  ⟨447, 402, 3, 10, 102⟩,
  ⟨447, 404, 3, 10, 104⟩,
  ⟨447, 405, 3, 10, 112⟩,
  ⟨447, 416, 4, 6, 90⟩,
  ⟨447, 417, 4, 8, 106⟩,
  ⟨447, 418, 3, 9, 104⟩,
  ⟨447, 420, 3, 8, 106⟩,
  ⟨447, 421, 3, 10, 116⟩]

theorem erdos1011PriceS10A6L7EdgeRange447J0Keys : erdos1011PriceS10A6L7EdgeRange447J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange447J0Domain 447 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange447J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange447J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange447J0 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange447J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange447J0Keys erdos1011PriceS10A6L7EdgeRange447J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange447J0
