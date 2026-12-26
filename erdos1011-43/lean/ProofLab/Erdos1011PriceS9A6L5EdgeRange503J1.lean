import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange503J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (321 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange503J1Table : List Erdos1011PriceWitness := [
  ⟨503, 321, 2, 8, 68⟩,
  ⟨503, 322, 2, 8, 68⟩,
  ⟨503, 324, 3, 5, 66⟩,
  ⟨503, 325, 2, 8, 78⟩,
  ⟨503, 336, 3, 5, 66⟩,
  ⟨503, 338, 2, 8, 78⟩,
  ⟨503, 340, 3, 6, 80⟩,
  ⟨503, 352, 2, 8, 64⟩,
  ⟨503, 353, 2, 8, 74⟩,
  ⟨503, 354, 2, 8, 74⟩,
  ⟨503, 356, 2, 8, 74⟩,
  ⟨503, 357, 2, 8, 84⟩,
  ⟨503, 368, 2, 8, 74⟩,
  ⟨503, 370, 2, 8, 84⟩,
  ⟨503, 372, 2, 8, 84⟩,
  ⟨503, 384, 3, 5, 51⟩,
  ⟨503, 385, 2, 8, 68⟩,
  ⟨503, 386, 2, 8, 68⟩,
  ⟨503, 388, 3, 5, 66⟩,
  ⟨503, 389, 2, 8, 78⟩,
  ⟨503, 400, 3, 5, 66⟩,
  ⟨503, 402, 2, 8, 78⟩,
  ⟨503, 404, 3, 6, 80⟩,
  ⟨503, 416, 2, 8, 64⟩,
  ⟨503, 417, 2, 8, 74⟩,
  ⟨503, 418, 2, 8, 74⟩,
  ⟨503, 420, 2, 8, 74⟩,
  ⟨503, 421, 2, 8, 84⟩,
  ⟨503, 432, 2, 8, 74⟩,
  ⟨503, 434, 2, 8, 84⟩,
  ⟨503, 436, 2, 8, 84⟩,
  ⟨503, 448, 2, 8, 64⟩,
  ⟨503, 449, 2, 8, 74⟩,
  ⟨503, 450, 2, 8, 74⟩,
  ⟨503, 452, 2, 8, 74⟩,
  ⟨503, 453, 2, 8, 84⟩,
  ⟨503, 464, 2, 8, 74⟩,
  ⟨503, 466, 2, 8, 84⟩,
  ⟨503, 468, 2, 8, 84⟩,
  ⟨503, 480, 1, 10, 74⟩,
  ⟨503, 481, 0, 10, 78⟩,
  ⟨503, 482, 0, 10, 78⟩,
  ⟨503, 484, 0, 10, 78⟩,
  ⟨503, 485, 0, 10, 82⟩,
  ⟨503, 496, 0, 10, 78⟩,
  ⟨503, 498, 0, 10, 82⟩,
  ⟨503, 500, 0, 10, 82⟩]

theorem erdos1011PriceS9A6L5EdgeRange503J1Keys : erdos1011PriceS9A6L5EdgeRange503J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange503J1Domain 503 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange503J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange503J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange503J1 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 321 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange503J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange503J1Keys erdos1011PriceS9A6L5EdgeRange503J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange503J1
