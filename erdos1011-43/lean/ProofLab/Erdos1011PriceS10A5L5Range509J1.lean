import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range509J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (321 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range509J1Table : List Erdos1011PriceWitness := [
  ⟨509, 321, 4, 6, 90⟩,
  ⟨509, 324, 4, 6, 90⟩,
  ⟨509, 325, 4, 8, 106⟩,
  ⟨509, 328, 4, 8, 92⟩,
  ⟨509, 329, 4, 8, 106⟩,
  ⟨509, 336, 4, 8, 92⟩,
  ⟨509, 340, 4, 8, 106⟩,
  ⟨509, 352, 3, 8, 92⟩,
  ⟨509, 353, 3, 8, 104⟩,
  ⟨509, 356, 3, 8, 104⟩,
  ⟨509, 357, 3, 10, 114⟩,
  ⟨509, 360, 3, 10, 102⟩,
  ⟨509, 361, 3, 10, 108⟩,
  ⟨509, 368, 3, 10, 102⟩,
  ⟨509, 372, 3, 10, 108⟩,
  ⟨509, 384, 4, 6, 70⟩,
  ⟨509, 385, 4, 6, 90⟩,
  ⟨509, 388, 4, 6, 90⟩,
  ⟨509, 389, 4, 8, 106⟩,
  ⟨509, 392, 4, 8, 92⟩,
  ⟨509, 393, 4, 8, 106⟩,
  ⟨509, 400, 4, 8, 92⟩,
  ⟨509, 404, 4, 8, 106⟩,
  ⟨509, 416, 3, 8, 92⟩,
  ⟨509, 417, 3, 8, 104⟩,
  ⟨509, 420, 3, 8, 104⟩,
  ⟨509, 421, 3, 10, 114⟩,
  ⟨509, 424, 3, 10, 102⟩,
  ⟨509, 425, 3, 10, 108⟩,
  ⟨509, 432, 3, 10, 102⟩,
  ⟨509, 436, 3, 10, 108⟩,
  ⟨509, 448, 3, 8, 92⟩,
  ⟨509, 449, 3, 8, 104⟩,
  ⟨509, 452, 3, 8, 104⟩,
  ⟨509, 453, 3, 10, 114⟩,
  ⟨509, 456, 3, 10, 102⟩,
  ⟨509, 457, 3, 10, 108⟩,
  ⟨509, 464, 3, 10, 102⟩,
  ⟨509, 468, 3, 10, 108⟩,
  ⟨509, 480, 2, 10, 98⟩,
  ⟨509, 481, 0, 10, 98⟩,
  ⟨509, 484, 0, 10, 98⟩,
  ⟨509, 488, 2, 10, 96⟩,
  ⟨509, 496, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L5Range509J1Keys : erdos1011PriceS10A5L5Range509J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range509J1Domain 509 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range509J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range509J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range509J1 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 321 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range509J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range509J1Keys erdos1011PriceS10A5L5Range509J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range509J1
