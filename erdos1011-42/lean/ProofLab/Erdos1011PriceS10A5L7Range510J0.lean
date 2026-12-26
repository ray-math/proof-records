import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range510J0Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A5L7Range510J0Table : List Erdos1011PriceWitness := [
  ⟨510, 2, 4, 2, 44⟩,
  ⟨510, 4, 4, 4, 44⟩,
  ⟨510, 8, 4, 4, 44⟩,
  ⟨510, 10, 4, 4, 70⟩,
  ⟨510, 16, 4, 4, 44⟩,
  ⟨510, 18, 4, 4, 70⟩,
  ⟨510, 20, 4, 6, 70⟩,
  ⟨510, 32, 4, 4, 44⟩,
  ⟨510, 34, 4, 4, 70⟩,
  ⟨510, 36, 4, 6, 70⟩,
  ⟨510, 40, 4, 6, 70⟩,
  ⟨510, 42, 4, 6, 90⟩,
  ⟨510, 64, 4, 2, 44⟩,
  ⟨510, 66, 4, 4, 70⟩,
  ⟨510, 68, 4, 4, 70⟩,
  ⟨510, 72, 4, 4, 70⟩,
  ⟨510, 74, 4, 6, 90⟩,
  ⟨510, 80, 4, 4, 70⟩,
  ⟨510, 82, 4, 6, 90⟩,
  ⟨510, 84, 4, 6, 90⟩,
  ⟨510, 128, 4, 4, 44⟩,
  ⟨510, 130, 4, 4, 70⟩,
  ⟨510, 132, 4, 6, 70⟩,
  ⟨510, 136, 4, 6, 70⟩,
  ⟨510, 138, 4, 6, 90⟩,
  ⟨510, 144, 4, 6, 70⟩,
  ⟨510, 146, 4, 6, 90⟩,
  ⟨510, 148, 4, 8, 92⟩,
  ⟨510, 160, 4, 6, 70⟩,
  ⟨510, 162, 4, 6, 90⟩,
  ⟨510, 164, 3, 8, 92⟩,
  ⟨510, 168, 4, 8, 92⟩,
  ⟨510, 170, 4, 8, 106⟩,
  ⟨510, 192, 4, 4, 70⟩,
  ⟨510, 194, 4, 6, 90⟩,
  ⟨510, 196, 4, 6, 90⟩,
  ⟨510, 200, 4, 6, 90⟩,
  ⟨510, 202, 4, 8, 106⟩,
  ⟨510, 208, 4, 6, 90⟩,
  ⟨510, 210, 4, 8, 106⟩,
  ⟨510, 212, 4, 8, 106⟩,
  ⟨510, 256, 4, 4, 44⟩,
  ⟨510, 258, 4, 4, 70⟩,
  ⟨510, 260, 4, 6, 70⟩,
  ⟨510, 264, 4, 6, 70⟩,
  ⟨510, 266, 4, 6, 90⟩,
  ⟨510, 272, 4, 6, 70⟩,
  ⟨510, 274, 4, 6, 90⟩,
  ⟨510, 276, 4, 8, 92⟩,
  ⟨510, 288, 4, 6, 70⟩,
  ⟨510, 290, 4, 6, 90⟩,
  ⟨510, 292, 3, 8, 92⟩,
  ⟨510, 296, 4, 8, 92⟩,
  ⟨510, 298, 4, 8, 106⟩,
  ⟨510, 320, 4, 4, 70⟩,
  ⟨510, 322, 4, 6, 90⟩,
  ⟨510, 324, 4, 6, 90⟩,
  ⟨510, 328, 4, 6, 90⟩,
  ⟨510, 330, 4, 8, 106⟩,
  ⟨510, 336, 4, 6, 90⟩,
  ⟨510, 338, 4, 8, 106⟩,
  ⟨510, 340, 4, 8, 106⟩,
  ⟨510, 384, 4, 6, 70⟩,
  ⟨510, 386, 4, 6, 90⟩,
  ⟨510, 388, 3, 8, 90⟩,
  ⟨510, 392, 3, 8, 92⟩,
  ⟨510, 394, 3, 8, 104⟩,
  ⟨510, 400, 3, 8, 92⟩,
  ⟨510, 402, 3, 8, 104⟩,
  ⟨510, 404, 3, 10, 102⟩,
  ⟨510, 416, 3, 8, 90⟩,
  ⟨510, 418, 3, 8, 102⟩,
  ⟨510, 420, 3, 10, 100⟩,
  ⟨510, 424, 3, 10, 102⟩,
  ⟨510, 426, 3, 10, 108⟩,
  ⟨510, 448, 4, 6, 90⟩,
  ⟨510, 450, 4, 8, 106⟩,
  ⟨510, 452, 3, 8, 102⟩,
  ⟨510, 456, 3, 8, 104⟩,
  ⟨510, 458, 3, 10, 114⟩]

theorem erdos1011PriceS10A5L7Range510J0Keys : erdos1011PriceS10A5L7Range510J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range510J0Domain 510 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range510J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range510J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range510J0 {R J : Nat}
    (hR : 510 ≤ R ∧ R < 511) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range510J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range510J0Keys erdos1011PriceS10A5L7Range510J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range510J0
