import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range510J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (322 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range510J1Table : List Erdos1011PriceWitness := [
  ⟨510, 322, 4, 6, 90⟩,
  ⟨510, 324, 4, 8, 92⟩,
  ⟨510, 328, 4, 8, 92⟩,
  ⟨510, 330, 4, 8, 106⟩,
  ⟨510, 336, 4, 6, 90⟩,
  ⟨510, 338, 4, 8, 106⟩,
  ⟨510, 340, 4, 8, 106⟩,
  ⟨510, 352, 3, 8, 92⟩,
  ⟨510, 354, 3, 8, 104⟩,
  ⟨510, 356, 3, 10, 102⟩,
  ⟨510, 360, 3, 10, 102⟩,
  ⟨510, 362, 3, 10, 108⟩,
  ⟨510, 368, 3, 8, 104⟩,
  ⟨510, 370, 3, 10, 114⟩,
  ⟨510, 372, 3, 10, 108⟩,
  ⟨510, 384, 4, 6, 70⟩,
  ⟨510, 386, 4, 6, 90⟩,
  ⟨510, 388, 4, 8, 92⟩,
  ⟨510, 392, 4, 8, 92⟩,
  ⟨510, 394, 4, 8, 106⟩,
  ⟨510, 400, 4, 6, 90⟩,
  ⟨510, 402, 4, 8, 106⟩,
  ⟨510, 404, 4, 8, 106⟩,
  ⟨510, 416, 3, 8, 92⟩,
  ⟨510, 418, 3, 8, 104⟩,
  ⟨510, 420, 3, 10, 102⟩,
  ⟨510, 424, 3, 10, 102⟩,
  ⟨510, 426, 3, 10, 108⟩,
  ⟨510, 432, 3, 8, 104⟩,
  ⟨510, 434, 3, 10, 114⟩,
  ⟨510, 436, 3, 10, 108⟩,
  ⟨510, 448, 3, 8, 92⟩,
  ⟨510, 450, 3, 8, 104⟩,
  ⟨510, 452, 3, 10, 102⟩,
  ⟨510, 456, 3, 10, 102⟩,
  ⟨510, 458, 3, 10, 108⟩,
  ⟨510, 464, 3, 8, 104⟩,
  ⟨510, 466, 3, 10, 114⟩,
  ⟨510, 468, 3, 10, 108⟩,
  ⟨510, 480, 2, 10, 98⟩,
  ⟨510, 482, 0, 10, 98⟩,
  ⟨510, 484, 2, 10, 96⟩,
  ⟨510, 488, 2, 10, 96⟩,
  ⟨510, 496, 0, 10, 98⟩]

theorem erdos1011PriceS10A5L5Range510J1Keys : erdos1011PriceS10A5L5Range510J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range510J1Domain 510 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range510J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range510J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range510J1 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 322 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range510J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range510J1Keys erdos1011PriceS10A5L5Range510J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range510J1
