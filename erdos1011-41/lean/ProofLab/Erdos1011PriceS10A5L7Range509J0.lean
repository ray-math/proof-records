import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range509J0Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS10A5L7Range509J0Table : List Erdos1011PriceWitness := [
  ⟨509, 1, 4, 2, 44⟩,
  ⟨509, 4, 4, 2, 44⟩,
  ⟨509, 5, 4, 4, 70⟩,
  ⟨509, 8, 4, 4, 44⟩,
  ⟨509, 9, 4, 4, 70⟩,
  ⟨509, 16, 4, 4, 44⟩,
  ⟨509, 17, 4, 4, 70⟩,
  ⟨509, 20, 4, 4, 70⟩,
  ⟨509, 21, 4, 6, 90⟩,
  ⟨509, 32, 4, 4, 44⟩,
  ⟨509, 33, 4, 4, 70⟩,
  ⟨509, 36, 4, 4, 70⟩,
  ⟨509, 37, 4, 6, 90⟩,
  ⟨509, 40, 4, 6, 70⟩,
  ⟨509, 41, 4, 6, 90⟩,
  ⟨509, 64, 4, 4, 44⟩,
  ⟨509, 68, 4, 4, 70⟩,
  ⟨509, 72, 4, 6, 70⟩,
  ⟨509, 80, 4, 6, 70⟩,
  ⟨509, 84, 4, 6, 90⟩,
  ⟨509, 128, 4, 4, 44⟩,
  ⟨509, 129, 4, 4, 70⟩,
  ⟨509, 132, 4, 4, 70⟩,
  ⟨509, 133, 4, 6, 90⟩,
  ⟨509, 136, 4, 6, 70⟩,
  ⟨509, 137, 4, 6, 90⟩,
  ⟨509, 144, 4, 6, 70⟩,
  ⟨509, 145, 4, 6, 90⟩,
  ⟨509, 148, 4, 6, 90⟩,
  ⟨509, 149, 4, 8, 106⟩,
  ⟨509, 160, 4, 6, 70⟩,
  ⟨509, 161, 4, 6, 90⟩,
  ⟨509, 164, 4, 6, 90⟩,
  ⟨509, 165, 4, 8, 106⟩,
  ⟨509, 168, 4, 8, 92⟩,
  ⟨509, 169, 4, 8, 106⟩,
  ⟨509, 192, 4, 6, 70⟩,
  ⟨509, 196, 4, 6, 90⟩,
  ⟨509, 200, 3, 8, 92⟩,
  ⟨509, 208, 4, 8, 92⟩,
  ⟨509, 212, 4, 8, 106⟩,
  ⟨509, 256, 4, 4, 44⟩,
  ⟨509, 257, 4, 4, 70⟩,
  ⟨509, 260, 4, 4, 70⟩,
  ⟨509, 261, 4, 6, 90⟩,
  ⟨509, 264, 4, 6, 70⟩,
  ⟨509, 265, 4, 6, 90⟩,
  ⟨509, 272, 4, 6, 70⟩,
  ⟨509, 273, 4, 6, 90⟩,
  ⟨509, 276, 4, 6, 90⟩,
  ⟨509, 277, 4, 8, 106⟩,
  ⟨509, 288, 4, 6, 70⟩,
  ⟨509, 289, 4, 6, 90⟩,
  ⟨509, 292, 4, 6, 90⟩,
  ⟨509, 293, 4, 8, 106⟩,
  ⟨509, 296, 4, 8, 92⟩,
  ⟨509, 297, 4, 8, 106⟩,
  ⟨509, 320, 4, 6, 70⟩,
  ⟨509, 324, 4, 6, 90⟩,
  ⟨509, 328, 3, 8, 92⟩,
  ⟨509, 336, 4, 8, 92⟩,
  ⟨509, 340, 4, 8, 106⟩,
  ⟨509, 384, 4, 6, 70⟩,
  ⟨509, 385, 4, 6, 90⟩,
  ⟨509, 388, 4, 6, 90⟩,
  ⟨509, 389, 4, 8, 106⟩,
  ⟨509, 392, 3, 8, 90⟩,
  ⟨509, 393, 3, 8, 102⟩,
  ⟨509, 400, 3, 8, 92⟩,
  ⟨509, 401, 3, 8, 104⟩,
  ⟨509, 404, 3, 8, 104⟩,
  ⟨509, 405, 3, 10, 114⟩,
  ⟨509, 416, 3, 8, 92⟩,
  ⟨509, 417, 3, 8, 104⟩,
  ⟨509, 420, 3, 8, 104⟩,
  ⟨509, 421, 3, 10, 114⟩,
  ⟨509, 424, 3, 10, 102⟩,
  ⟨509, 425, 3, 10, 108⟩,
  ⟨509, 448, 3, 8, 90⟩,
  ⟨509, 452, 3, 8, 102⟩]

theorem erdos1011PriceS10A5L7Range509J0Keys : erdos1011PriceS10A5L7Range509J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range509J0Domain 509 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range509J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range509J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range509J0 {R J : Nat}
    (hR : 509 ≤ R ∧ R < 510) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L7Range509J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range509J0Keys erdos1011PriceS10A5L7Range509J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range509J0
