import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1005J0Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS10A5L5Range1005J0Table : List Erdos1011PriceWitness := [
  ⟨1005, 1, 4, 0, 40⟩,
  ⟨1005, 4, 4, 2, 42⟩,
  ⟨1005, 5, 4, 2, 66⟩,
  ⟨1005, 8, 4, 2, 42⟩,
  ⟨1005, 9, 4, 2, 66⟩,
  ⟨1005, 32, 4, 4, 42⟩,
  ⟨1005, 33, 4, 4, 66⟩,
  ⟨1005, 36, 4, 4, 68⟩,
  ⟨1005, 37, 4, 4, 86⟩,
  ⟨1005, 40, 4, 4, 68⟩,
  ⟨1005, 41, 4, 4, 86⟩,
  ⟨1005, 64, 4, 4, 42⟩,
  ⟨1005, 65, 4, 4, 66⟩,
  ⟨1005, 68, 4, 4, 68⟩,
  ⟨1005, 69, 4, 4, 86⟩,
  ⟨1005, 72, 4, 4, 68⟩,
  ⟨1005, 73, 4, 4, 86⟩,
  ⟨1005, 96, 4, 6, 68⟩,
  ⟨1005, 97, 4, 6, 86⟩,
  ⟨1005, 100, 4, 6, 88⟩,
  ⟨1005, 101, 4, 6, 100⟩,
  ⟨1005, 104, 4, 6, 88⟩,
  ⟨1005, 105, 4, 6, 100⟩,
  ⟨1005, 128, 4, 4, 42⟩,
  ⟨1005, 129, 4, 4, 66⟩,
  ⟨1005, 132, 4, 4, 68⟩,
  ⟨1005, 133, 4, 4, 86⟩,
  ⟨1005, 136, 4, 4, 68⟩,
  ⟨1005, 137, 4, 4, 86⟩,
  ⟨1005, 160, 4, 6, 68⟩,
  ⟨1005, 161, 4, 6, 86⟩,
  ⟨1005, 164, 4, 6, 88⟩,
  ⟨1005, 165, 4, 6, 100⟩,
  ⟨1005, 168, 4, 6, 88⟩,
  ⟨1005, 169, 4, 6, 100⟩,
  ⟨1005, 192, 4, 6, 68⟩,
  ⟨1005, 193, 4, 6, 86⟩,
  ⟨1005, 196, 4, 6, 88⟩,
  ⟨1005, 197, 4, 6, 100⟩,
  ⟨1005, 200, 4, 6, 88⟩,
  ⟨1005, 201, 4, 6, 100⟩,
  ⟨1005, 224, 3, 8, 85⟩,
  ⟨1005, 225, 3, 8, 96⟩,
  ⟨1005, 228, 3, 8, 97⟩,
  ⟨1005, 229, 3, 8, 104⟩,
  ⟨1005, 232, 3, 8, 97⟩,
  ⟨1005, 233, 3, 8, 104⟩,
  ⟨1005, 256, 4, 4, 42⟩,
  ⟨1005, 257, 4, 4, 66⟩,
  ⟨1005, 260, 4, 4, 68⟩,
  ⟨1005, 261, 4, 4, 86⟩,
  ⟨1005, 264, 4, 4, 68⟩,
  ⟨1005, 265, 4, 4, 86⟩,
  ⟨1005, 288, 4, 6, 68⟩,
  ⟨1005, 289, 4, 6, 86⟩,
  ⟨1005, 292, 4, 6, 88⟩,
  ⟨1005, 293, 4, 6, 100⟩,
  ⟨1005, 296, 4, 6, 88⟩,
  ⟨1005, 297, 4, 6, 100⟩,
  ⟨1005, 320, 4, 6, 68⟩,
  ⟨1005, 321, 4, 6, 86⟩,
  ⟨1005, 324, 4, 6, 88⟩,
  ⟨1005, 325, 4, 6, 100⟩,
  ⟨1005, 328, 4, 6, 88⟩,
  ⟨1005, 329, 4, 6, 100⟩,
  ⟨1005, 352, 3, 8, 85⟩,
  ⟨1005, 353, 3, 8, 96⟩,
  ⟨1005, 356, 3, 8, 97⟩,
  ⟨1005, 357, 3, 8, 104⟩,
  ⟨1005, 360, 3, 8, 97⟩,
  ⟨1005, 361, 3, 8, 104⟩,
  ⟨1005, 384, 4, 6, 68⟩,
  ⟨1005, 385, 4, 6, 86⟩,
  ⟨1005, 388, 4, 6, 88⟩,
  ⟨1005, 389, 4, 6, 100⟩,
  ⟨1005, 392, 4, 6, 88⟩,
  ⟨1005, 393, 4, 6, 100⟩,
  ⟨1005, 416, 3, 8, 85⟩,
  ⟨1005, 417, 3, 8, 96⟩,
  ⟨1005, 420, 3, 8, 97⟩]

theorem erdos1011PriceS10A5L5Range1005J0Keys : erdos1011PriceS10A5L5Range1005J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1005J0Domain 1005 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1005J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1005J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1005J0 {R J : Nat}
    (hR : 1005 ≤ R ∧ R < 1006) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1005J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1005J0Keys erdos1011PriceS10A5L5Range1005J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1005J0
