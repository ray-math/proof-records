import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range507J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (321 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range507J1Table : List Erdos1011PriceWitness := [
  ⟨507, 321, 4, 8, 92⟩,
  ⟨507, 322, 4, 6, 90⟩,
  ⟨507, 328, 4, 6, 90⟩,
  ⟨507, 329, 4, 8, 106⟩,
  ⟨507, 330, 4, 8, 106⟩,
  ⟨507, 336, 4, 8, 92⟩,
  ⟨507, 338, 4, 8, 106⟩,
  ⟨507, 352, 3, 8, 92⟩,
  ⟨507, 353, 3, 10, 102⟩,
  ⟨507, 354, 3, 8, 104⟩,
  ⟨507, 360, 3, 8, 104⟩,
  ⟨507, 361, 3, 10, 108⟩,
  ⟨507, 362, 3, 10, 114⟩,
  ⟨507, 368, 3, 10, 102⟩,
  ⟨507, 370, 3, 10, 108⟩,
  ⟨507, 384, 4, 6, 70⟩,
  ⟨507, 385, 4, 8, 92⟩,
  ⟨507, 386, 4, 6, 90⟩,
  ⟨507, 392, 4, 6, 90⟩,
  ⟨507, 393, 4, 8, 106⟩,
  ⟨507, 394, 4, 8, 106⟩,
  ⟨507, 400, 4, 8, 92⟩,
  ⟨507, 402, 4, 8, 106⟩,
  ⟨507, 416, 3, 8, 92⟩,
  ⟨507, 417, 3, 10, 102⟩,
  ⟨507, 418, 3, 8, 104⟩,
  ⟨507, 424, 3, 8, 104⟩,
  ⟨507, 425, 3, 10, 108⟩,
  ⟨507, 426, 3, 10, 114⟩,
  ⟨507, 432, 3, 10, 102⟩,
  ⟨507, 434, 3, 10, 108⟩,
  ⟨507, 448, 3, 8, 92⟩,
  ⟨507, 449, 3, 10, 102⟩,
  ⟨507, 450, 3, 8, 104⟩,
  ⟨507, 456, 3, 8, 104⟩,
  ⟨507, 457, 3, 10, 108⟩,
  ⟨507, 458, 3, 10, 114⟩,
  ⟨507, 464, 3, 10, 102⟩,
  ⟨507, 466, 3, 10, 108⟩,
  ⟨507, 480, 2, 10, 98⟩,
  ⟨507, 481, 2, 10, 96⟩,
  ⟨507, 482, 0, 10, 98⟩,
  ⟨507, 488, 0, 10, 98⟩,
  ⟨507, 496, 2, 10, 96⟩]

theorem erdos1011PriceS10A5L5Range507J1Keys : erdos1011PriceS10A5L5Range507J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range507J1Domain 507 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range507J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range507J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range507J1 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 321 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range507J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range507J1Keys erdos1011PriceS10A5L5Range507J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range507J1
