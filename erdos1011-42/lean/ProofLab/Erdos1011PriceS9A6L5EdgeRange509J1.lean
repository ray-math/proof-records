import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange509J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (321 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange509J1Table : List Erdos1011PriceWitness := [
  ⟨509, 321, 3, 5, 66⟩,
  ⟨509, 324, 3, 5, 66⟩,
  ⟨509, 325, 3, 6, 80⟩,
  ⟨509, 328, 2, 8, 68⟩,
  ⟨509, 329, 2, 8, 78⟩,
  ⟨509, 336, 2, 8, 68⟩,
  ⟨509, 340, 2, 8, 78⟩,
  ⟨509, 352, 2, 8, 64⟩,
  ⟨509, 353, 2, 8, 74⟩,
  ⟨509, 356, 2, 8, 74⟩,
  ⟨509, 357, 2, 8, 84⟩,
  ⟨509, 360, 2, 8, 74⟩,
  ⟨509, 361, 2, 8, 84⟩,
  ⟨509, 368, 2, 8, 74⟩,
  ⟨509, 372, 2, 8, 84⟩,
  ⟨509, 384, 3, 5, 51⟩,
  ⟨509, 385, 3, 5, 66⟩,
  ⟨509, 388, 3, 5, 66⟩,
  ⟨509, 389, 3, 6, 80⟩,
  ⟨509, 392, 2, 8, 68⟩,
  ⟨509, 393, 2, 8, 78⟩,
  ⟨509, 400, 2, 8, 68⟩,
  ⟨509, 404, 2, 8, 78⟩,
  ⟨509, 416, 2, 8, 64⟩,
  ⟨509, 417, 2, 8, 74⟩,
  ⟨509, 420, 2, 8, 74⟩,
  ⟨509, 421, 2, 8, 84⟩,
  ⟨509, 424, 2, 8, 74⟩,
  ⟨509, 425, 2, 8, 84⟩,
  ⟨509, 432, 2, 8, 74⟩,
  ⟨509, 436, 2, 8, 84⟩,
  ⟨509, 448, 2, 8, 64⟩,
  ⟨509, 449, 2, 8, 74⟩,
  ⟨509, 452, 2, 8, 74⟩,
  ⟨509, 453, 2, 8, 84⟩,
  ⟨509, 456, 2, 8, 74⟩,
  ⟨509, 457, 2, 8, 84⟩,
  ⟨509, 464, 2, 8, 74⟩,
  ⟨509, 468, 2, 8, 84⟩,
  ⟨509, 480, 1, 10, 74⟩,
  ⟨509, 481, 0, 10, 78⟩,
  ⟨509, 484, 0, 10, 78⟩,
  ⟨509, 485, 0, 10, 82⟩,
  ⟨509, 488, 0, 10, 78⟩,
  ⟨509, 489, 0, 10, 82⟩,
  ⟨509, 496, 0, 10, 78⟩,
  ⟨509, 500, 0, 10, 82⟩]

theorem erdos1011PriceS9A6L5EdgeRange509J1Keys : erdos1011PriceS9A6L5EdgeRange509J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange509J1Domain 509 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange509J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange509J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange509J1 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 321 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange509J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange509J1Keys erdos1011PriceS9A6L5EdgeRange509J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange509J1
