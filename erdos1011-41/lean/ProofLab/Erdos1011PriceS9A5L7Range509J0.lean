import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range509J0Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS9A5L7Range509J0Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 3, 1, 29⟩,
  ⟨509, 4, 3, 1, 29⟩,
  ⟨509, 5, 3, 3, 49⟩,
  ⟨509, 8, 3, 3, 30⟩,
  ⟨509, 9, 3, 3, 49⟩,
  ⟨509, 16, 3, 3, 30⟩,
  ⟨509, 17, 3, 3, 49⟩,
  ⟨509, 20, 3, 3, 49⟩,
  ⟨509, 21, 3, 4, 66⟩,
  ⟨509, 32, 3, 3, 30⟩,
  ⟨509, 33, 3, 3, 49⟩,
  ⟨509, 36, 3, 3, 49⟩,
  ⟨509, 37, 3, 4, 66⟩,
  ⟨509, 40, 3, 5, 51⟩,
  ⟨509, 41, 3, 5, 66⟩,
  ⟨509, 64, 3, 3, 30⟩,
  ⟨509, 68, 3, 3, 49⟩,
  ⟨509, 72, 3, 5, 51⟩,
  ⟨509, 80, 3, 5, 51⟩,
  ⟨509, 84, 3, 5, 66⟩,
  ⟨509, 128, 3, 3, 30⟩,
  ⟨509, 129, 3, 3, 49⟩,
  ⟨509, 132, 3, 3, 49⟩,
  ⟨509, 133, 3, 5, 66⟩,
  ⟨509, 136, 3, 5, 51⟩,
  ⟨509, 137, 2, 6, 66⟩,
  ⟨509, 144, 3, 5, 51⟩,
  ⟨509, 145, 3, 5, 66⟩,
  ⟨509, 148, 3, 5, 66⟩,
  ⟨509, 149, 3, 6, 79⟩,
  ⟨509, 160, 3, 5, 51⟩,
  ⟨509, 161, 3, 5, 66⟩,
  ⟨509, 164, 3, 5, 66⟩,
  ⟨509, 165, 3, 6, 79⟩,
  ⟨509, 168, 2, 6, 66⟩,
  ⟨509, 169, 2, 6, 78⟩,
  ⟨509, 192, 3, 5, 51⟩,
  ⟨509, 196, 2, 6, 66⟩,
  ⟨509, 200, 2, 6, 62⟩,
  ⟨509, 208, 2, 6, 66⟩,
  ⟨509, 212, 2, 6, 78⟩,
  ⟨509, 256, 3, 3, 30⟩,
  ⟨509, 257, 3, 3, 49⟩,
  ⟨509, 260, 3, 3, 49⟩,
  ⟨509, 261, 3, 5, 66⟩,
  ⟨509, 264, 3, 5, 51⟩,
  ⟨509, 265, 2, 6, 66⟩,
  ⟨509, 272, 3, 5, 51⟩,
  ⟨509, 273, 3, 5, 66⟩,
  ⟨509, 276, 3, 5, 66⟩,
  ⟨509, 277, 3, 6, 79⟩,
  ⟨509, 288, 3, 5, 51⟩,
  ⟨509, 289, 3, 5, 66⟩,
  ⟨509, 292, 3, 5, 66⟩,
  ⟨509, 293, 3, 6, 79⟩,
  ⟨509, 296, 2, 6, 66⟩,
  ⟨509, 297, 2, 6, 78⟩,
  ⟨509, 320, 3, 5, 51⟩,
  ⟨509, 324, 2, 6, 66⟩,
  ⟨509, 328, 2, 6, 62⟩,
  ⟨509, 336, 2, 6, 66⟩,
  ⟨509, 340, 2, 6, 78⟩,
  ⟨509, 384, 2, 6, 50⟩,
  ⟨509, 385, 2, 6, 62⟩,
  ⟨509, 388, 2, 6, 62⟩,
  ⟨509, 389, 2, 6, 76⟩,
  ⟨509, 392, 2, 6, 62⟩,
  ⟨509, 393, 2, 8, 72⟩,
  ⟨509, 400, 2, 6, 62⟩,
  ⟨509, 401, 2, 6, 74⟩,
  ⟨509, 404, 2, 8, 74⟩,
  ⟨509, 405, 2, 8, 82⟩,
  ⟨509, 416, 2, 6, 62⟩,
  ⟨509, 417, 2, 8, 74⟩,
  ⟨509, 420, 2, 6, 74⟩,
  ⟨509, 421, 2, 8, 82⟩,
  ⟨509, 424, 2, 8, 72⟩,
  ⟨509, 425, 2, 8, 80⟩,
  ⟨509, 448, 2, 6, 62⟩,
  ⟨509, 452, 2, 8, 72⟩]

theorem erdos1011PriceS9A5L7Range509J0Keys : erdos1011PriceS9A5L7Range509J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range509J0Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A5L7Range509J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range509J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range509J0 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS9A5L7Range509J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range509J0Keys erdos1011PriceS9A5L7Range509J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range509J0
