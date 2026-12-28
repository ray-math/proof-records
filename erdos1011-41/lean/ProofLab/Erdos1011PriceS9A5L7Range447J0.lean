import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range447J0Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS9A5L7Range447J0Table : List Erdos1011PriceWitness := [
  ⟨447, 1, 3, 1, 29⟩,
  ⟨447, 2, 3, 3, 30⟩,
  ⟨447, 4, 3, 3, 30⟩,
  ⟨447, 5, 3, 3, 49⟩,
  ⟨447, 8, 3, 3, 30⟩,
  ⟨447, 9, 3, 3, 49⟩,
  ⟨447, 10, 3, 5, 51⟩,
  ⟨447, 16, 3, 3, 30⟩,
  ⟨447, 17, 3, 3, 49⟩,
  ⟨447, 18, 3, 5, 51⟩,
  ⟨447, 20, 3, 5, 51⟩,
  ⟨447, 21, 3, 5, 66⟩,
  ⟨447, 32, 3, 1, 29⟩,
  ⟨447, 33, 3, 3, 49⟩,
  ⟨447, 34, 3, 3, 49⟩,
  ⟨447, 36, 3, 3, 49⟩,
  ⟨447, 37, 3, 4, 66⟩,
  ⟨447, 40, 3, 3, 49⟩,
  ⟨447, 41, 3, 4, 66⟩,
  ⟨447, 42, 3, 5, 66⟩,
  ⟨447, 128, 3, 3, 30⟩,
  ⟨447, 129, 3, 3, 49⟩,
  ⟨447, 130, 3, 5, 51⟩,
  ⟨447, 132, 3, 5, 51⟩,
  ⟨447, 133, 3, 5, 66⟩,
  ⟨447, 136, 3, 5, 51⟩,
  ⟨447, 137, 3, 5, 66⟩,
  ⟨447, 138, 2, 6, 66⟩,
  ⟨447, 144, 3, 5, 51⟩,
  ⟨447, 145, 2, 6, 66⟩,
  ⟨447, 146, 2, 6, 62⟩,
  ⟨447, 148, 2, 6, 66⟩,
  ⟨447, 149, 2, 6, 78⟩,
  ⟨447, 160, 3, 3, 49⟩,
  ⟨447, 161, 3, 5, 66⟩,
  ⟨447, 162, 2, 6, 66⟩,
  ⟨447, 164, 3, 5, 66⟩,
  ⟨447, 165, 3, 6, 79⟩,
  ⟨447, 168, 3, 5, 66⟩,
  ⟨447, 169, 3, 6, 79⟩,
  ⟨447, 170, 2, 6, 78⟩,
  ⟨447, 256, 3, 3, 30⟩,
  ⟨447, 257, 3, 3, 49⟩,
  ⟨447, 258, 3, 5, 51⟩,
  ⟨447, 260, 3, 5, 51⟩,
  ⟨447, 261, 3, 5, 66⟩,
  ⟨447, 264, 3, 5, 51⟩,
  ⟨447, 265, 3, 5, 66⟩,
  ⟨447, 266, 2, 6, 66⟩,
  ⟨447, 272, 3, 5, 51⟩,
  ⟨447, 273, 2, 6, 66⟩,
  ⟨447, 274, 2, 6, 62⟩,
  ⟨447, 276, 2, 6, 66⟩,
  ⟨447, 277, 2, 6, 78⟩,
  ⟨447, 288, 3, 3, 49⟩,
  ⟨447, 289, 3, 5, 66⟩,
  ⟨447, 290, 2, 6, 66⟩,
  ⟨447, 292, 3, 5, 66⟩,
  ⟨447, 293, 3, 6, 79⟩,
  ⟨447, 296, 3, 5, 66⟩,
  ⟨447, 297, 3, 6, 79⟩,
  ⟨447, 298, 2, 6, 78⟩,
  ⟨447, 384, 2, 6, 50⟩,
  ⟨447, 385, 2, 6, 62⟩,
  ⟨447, 386, 2, 6, 62⟩,
  ⟨447, 388, 2, 6, 62⟩,
  ⟨447, 389, 2, 8, 74⟩,
  ⟨447, 392, 2, 6, 62⟩,
  ⟨447, 393, 2, 6, 74⟩,
  ⟨447, 394, 2, 8, 72⟩,
  ⟨447, 400, 2, 6, 62⟩,
  ⟨447, 401, 2, 8, 72⟩,
  ⟨447, 402, 2, 8, 70⟩,
  ⟨447, 404, 2, 8, 72⟩,
  ⟨447, 405, 2, 8, 80⟩,
  ⟨447, 416, 2, 6, 62⟩,
  ⟨447, 417, 2, 6, 76⟩,
  ⟨447, 418, 2, 8, 72⟩,
  ⟨447, 420, 2, 6, 74⟩,
  ⟨447, 421, 2, 8, 82⟩]

theorem erdos1011PriceS9A5L7Range447J0Keys : erdos1011PriceS9A5L7Range447J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range447J0Domain 447 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range447J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range447J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range447J0 {R J : Nat}
    (hR : 447 ≤ R ∧ R < 448) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L7Range447J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range447J0Keys erdos1011PriceS9A5L7Range447J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range447J0
