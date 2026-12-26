import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1015J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (321 ≤ J ∧ J < 645))
def erdos1011PriceS10A5L5Range1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 321, 3, 7, 80⟩,
  ⟨1015, 322, 3, 7, 80⟩,
  ⟨1015, 324, 3, 5, 76⟩,
  ⟨1015, 325, 3, 7, 94⟩,
  ⟨1015, 336, 3, 5, 76⟩,
  ⟨1015, 338, 3, 7, 94⟩,
  ⟨1015, 340, 3, 6, 94⟩,
  ⟨1015, 352, 3, 7, 80⟩,
  ⟨1015, 353, 2, 8, 88⟩,
  ⟨1015, 354, 2, 8, 88⟩,
  ⟨1015, 356, 2, 8, 94⟩,
  ⟨1015, 357, 2, 8, 98⟩,
  ⟨1015, 368, 2, 8, 94⟩,
  ⟨1015, 370, 2, 8, 98⟩,
  ⟨1015, 372, 2, 8, 104⟩,
  ⟨1015, 384, 3, 5, 58⟩,
  ⟨1015, 385, 3, 7, 80⟩,
  ⟨1015, 386, 3, 7, 80⟩,
  ⟨1015, 388, 3, 5, 76⟩,
  ⟨1015, 389, 3, 7, 94⟩,
  ⟨1015, 400, 3, 5, 76⟩,
  ⟨1015, 402, 3, 7, 94⟩,
  ⟨1015, 404, 3, 6, 94⟩,
  ⟨1015, 416, 3, 7, 80⟩,
  ⟨1015, 417, 2, 8, 88⟩,
  ⟨1015, 418, 2, 8, 88⟩,
  ⟨1015, 420, 2, 8, 94⟩,
  ⟨1015, 421, 2, 8, 98⟩,
  ⟨1015, 432, 2, 8, 94⟩,
  ⟨1015, 434, 2, 8, 98⟩,
  ⟨1015, 436, 2, 8, 104⟩,
  ⟨1015, 448, 3, 7, 80⟩,
  ⟨1015, 449, 2, 8, 88⟩,
  ⟨1015, 450, 2, 8, 88⟩,
  ⟨1015, 452, 2, 8, 94⟩,
  ⟨1015, 453, 2, 8, 98⟩,
  ⟨1015, 464, 2, 8, 94⟩,
  ⟨1015, 466, 2, 8, 98⟩,
  ⟨1015, 468, 2, 8, 104⟩,
  ⟨1015, 480, 2, 8, 84⟩,
  ⟨1015, 481, 2, 10, 96⟩,
  ⟨1015, 482, 2, 10, 96⟩,
  ⟨1015, 484, 2, 8, 94⟩,
  ⟨1015, 496, 2, 8, 94⟩,
  ⟨1015, 512, 3, 3, 34⟩,
  ⟨1015, 513, 3, 5, 58⟩,
  ⟨1015, 514, 3, 5, 58⟩,
  ⟨1015, 516, 3, 3, 56⟩,
  ⟨1015, 517, 3, 5, 76⟩,
  ⟨1015, 528, 3, 3, 56⟩,
  ⟨1015, 530, 3, 5, 76⟩,
  ⟨1015, 532, 3, 5, 76⟩,
  ⟨1015, 544, 3, 5, 58⟩,
  ⟨1015, 545, 3, 7, 80⟩,
  ⟨1015, 546, 3, 7, 80⟩,
  ⟨1015, 548, 3, 5, 76⟩,
  ⟨1015, 549, 3, 7, 94⟩,
  ⟨1015, 560, 3, 5, 76⟩,
  ⟨1015, 562, 3, 7, 94⟩,
  ⟨1015, 564, 3, 6, 94⟩,
  ⟨1015, 576, 3, 5, 58⟩,
  ⟨1015, 577, 3, 7, 80⟩,
  ⟨1015, 578, 3, 7, 80⟩,
  ⟨1015, 580, 3, 5, 76⟩,
  ⟨1015, 581, 3, 7, 94⟩,
  ⟨1015, 592, 3, 5, 76⟩,
  ⟨1015, 594, 3, 7, 94⟩,
  ⟨1015, 596, 3, 6, 94⟩,
  ⟨1015, 608, 3, 7, 80⟩,
  ⟨1015, 609, 2, 8, 88⟩,
  ⟨1015, 610, 2, 8, 88⟩,
  ⟨1015, 612, 2, 8, 94⟩,
  ⟨1015, 613, 2, 8, 98⟩,
  ⟨1015, 624, 2, 8, 94⟩,
  ⟨1015, 626, 2, 8, 98⟩,
  ⟨1015, 628, 2, 8, 104⟩,
  ⟨1015, 640, 3, 5, 58⟩,
  ⟨1015, 641, 3, 7, 80⟩,
  ⟨1015, 642, 3, 7, 80⟩,
  ⟨1015, 644, 3, 5, 76⟩]

theorem erdos1011PriceS10A5L5Range1015J1Keys : erdos1011PriceS10A5L5Range1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1015J1Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 321 ≤ J ∧ J < 645)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1015J1Keys erdos1011PriceS10A5L5Range1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1015J1
