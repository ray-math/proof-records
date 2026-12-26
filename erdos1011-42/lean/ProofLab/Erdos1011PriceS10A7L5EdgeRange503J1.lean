import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange503J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (321 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange503J1Table : List Erdos1011PriceWitness := [
  ⟨503, 321, 4, 8, 92⟩,
  ⟨503, 322, 4, 8, 92⟩,
  ⟨503, 324, 4, 6, 90⟩,
  ⟨503, 325, 4, 8, 106⟩,
  ⟨503, 336, 4, 6, 90⟩,
  ⟨503, 338, 4, 8, 106⟩,
  ⟨503, 340, 4, 8, 106⟩,
  ⟨503, 352, 4, 8, 92⟩,
  ⟨503, 353, 3, 10, 105⟩,
  ⟨503, 354, 3, 10, 105⟩,
  ⟨503, 356, 3, 9, 106⟩,
  ⟨503, 357, 3, 10, 114⟩,
  ⟨503, 368, 3, 9, 106⟩,
  ⟨503, 370, 3, 10, 114⟩,
  ⟨503, 372, 3, 10, 117⟩,
  ⟨503, 384, 4, 6, 70⟩,
  ⟨503, 385, 4, 8, 92⟩,
  ⟨503, 386, 4, 8, 92⟩,
  ⟨503, 388, 4, 6, 90⟩,
  ⟨503, 389, 4, 8, 106⟩,
  ⟨503, 400, 4, 6, 90⟩,
  ⟨503, 402, 4, 8, 106⟩,
  ⟨503, 404, 4, 8, 106⟩,
  ⟨503, 416, 4, 8, 92⟩,
  ⟨503, 417, 3, 10, 105⟩,
  ⟨503, 418, 3, 10, 105⟩,
  ⟨503, 420, 3, 9, 106⟩,
  ⟨503, 421, 3, 10, 114⟩,
  ⟨503, 432, 3, 9, 106⟩,
  ⟨503, 434, 3, 10, 114⟩,
  ⟨503, 436, 3, 10, 117⟩,
  ⟨503, 448, 4, 8, 92⟩,
  ⟨503, 449, 3, 10, 105⟩,
  ⟨503, 450, 3, 10, 105⟩,
  ⟨503, 452, 3, 9, 106⟩,
  ⟨503, 453, 3, 10, 114⟩,
  ⟨503, 464, 3, 9, 106⟩,
  ⟨503, 466, 3, 10, 114⟩,
  ⟨503, 468, 3, 10, 117⟩,
  ⟨503, 480, 2, 10, 104⟩,
  ⟨503, 481, 2, 12, 108⟩,
  ⟨503, 482, 2, 12, 108⟩,
  ⟨503, 484, 2, 12, 110⟩,
  ⟨503, 485, 1, 12, 112⟩,
  ⟨503, 496, 2, 12, 110⟩,
  ⟨503, 498, 1, 12, 112⟩,
  ⟨503, 500, 0, 12, 114⟩]

theorem erdos1011PriceS10A7L5EdgeRange503J1Keys : erdos1011PriceS10A7L5EdgeRange503J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange503J1Domain 503 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange503J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange503J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange503J1 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 321 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange503J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange503J1Keys erdos1011PriceS10A7L5EdgeRange503J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange503J1
