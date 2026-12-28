import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range495J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (321 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range495J1Table : List Erdos1011PriceWitness := [
  ⟨495, 321, 4, 6, 90⟩,
  ⟨495, 322, 4, 8, 92⟩,
  ⟨495, 324, 4, 8, 92⟩,
  ⟨495, 325, 4, 8, 106⟩,
  ⟨495, 328, 4, 6, 90⟩,
  ⟨495, 329, 4, 8, 106⟩,
  ⟨495, 330, 4, 8, 106⟩,
  ⟨495, 352, 3, 8, 92⟩,
  ⟨495, 353, 3, 8, 104⟩,
  ⟨495, 354, 3, 10, 102⟩,
  ⟨495, 356, 3, 10, 102⟩,
  ⟨495, 357, 3, 10, 108⟩,
  ⟨495, 360, 3, 8, 104⟩,
  ⟨495, 361, 3, 10, 114⟩,
  ⟨495, 362, 3, 10, 108⟩,
  ⟨495, 384, 4, 6, 70⟩,
  ⟨495, 385, 4, 6, 90⟩,
  ⟨495, 386, 4, 8, 92⟩,
  ⟨495, 388, 4, 8, 92⟩,
  ⟨495, 389, 4, 8, 106⟩,
  ⟨495, 392, 4, 6, 90⟩,
  ⟨495, 393, 4, 8, 106⟩,
  ⟨495, 394, 4, 8, 106⟩,
  ⟨495, 416, 3, 8, 92⟩,
  ⟨495, 417, 3, 8, 104⟩,
  ⟨495, 418, 3, 10, 102⟩,
  ⟨495, 420, 3, 10, 102⟩,
  ⟨495, 421, 3, 10, 108⟩,
  ⟨495, 424, 3, 8, 104⟩,
  ⟨495, 425, 3, 10, 114⟩,
  ⟨495, 426, 3, 10, 108⟩,
  ⟨495, 448, 3, 8, 92⟩,
  ⟨495, 449, 3, 8, 104⟩,
  ⟨495, 450, 3, 10, 102⟩,
  ⟨495, 452, 3, 10, 102⟩,
  ⟨495, 453, 3, 10, 108⟩,
  ⟨495, 456, 3, 8, 104⟩,
  ⟨495, 457, 3, 10, 114⟩,
  ⟨495, 458, 3, 10, 108⟩,
  ⟨495, 480, 2, 10, 98⟩,
  ⟨495, 481, 0, 10, 98⟩,
  ⟨495, 482, 2, 10, 96⟩,
  ⟨495, 484, 2, 10, 96⟩,
  ⟨495, 488, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range495J1Keys : erdos1011PriceS10A5L5Range495J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range495J1Domain 495 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range495J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range495J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range495J1 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 321 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range495J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range495J1Keys erdos1011PriceS10A5L5Range495J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range495J1
