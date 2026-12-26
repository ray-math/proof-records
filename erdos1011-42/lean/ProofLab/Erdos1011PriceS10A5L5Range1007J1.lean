import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1007J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (321 ≤ J ∧ J < 645))
def erdos1011PriceS10A5L5Range1007J1Table : List Erdos1011PriceWitness := [
  ⟨1007, 321, 3, 5, 76⟩,
  ⟨1007, 322, 3, 7, 80⟩,
  ⟨1007, 324, 3, 7, 80⟩,
  ⟨1007, 325, 3, 7, 94⟩,
  ⟨1007, 328, 3, 5, 76⟩,
  ⟨1007, 329, 3, 6, 94⟩,
  ⟨1007, 330, 3, 7, 94⟩,
  ⟨1007, 352, 3, 7, 80⟩,
  ⟨1007, 353, 2, 8, 94⟩,
  ⟨1007, 354, 2, 8, 88⟩,
  ⟨1007, 356, 2, 8, 88⟩,
  ⟨1007, 357, 2, 8, 98⟩,
  ⟨1007, 360, 2, 8, 94⟩,
  ⟨1007, 361, 2, 8, 104⟩,
  ⟨1007, 362, 2, 8, 98⟩,
  ⟨1007, 384, 3, 5, 58⟩,
  ⟨1007, 385, 3, 5, 76⟩,
  ⟨1007, 386, 3, 7, 80⟩,
  ⟨1007, 388, 3, 7, 80⟩,
  ⟨1007, 389, 3, 7, 94⟩,
  ⟨1007, 392, 3, 5, 76⟩,
  ⟨1007, 393, 3, 6, 94⟩,
  ⟨1007, 394, 3, 7, 94⟩,
  ⟨1007, 416, 3, 7, 80⟩,
  ⟨1007, 417, 2, 8, 94⟩,
  ⟨1007, 418, 2, 8, 88⟩,
  ⟨1007, 420, 2, 8, 88⟩,
  ⟨1007, 421, 2, 8, 98⟩,
  ⟨1007, 424, 2, 8, 94⟩,
  ⟨1007, 425, 2, 8, 104⟩,
  ⟨1007, 426, 2, 8, 98⟩,
  ⟨1007, 448, 3, 7, 80⟩,
  ⟨1007, 449, 2, 8, 94⟩,
  ⟨1007, 450, 2, 8, 88⟩,
  ⟨1007, 452, 2, 8, 88⟩,
  ⟨1007, 453, 2, 8, 98⟩,
  ⟨1007, 456, 2, 8, 94⟩,
  ⟨1007, 457, 2, 8, 104⟩,
  ⟨1007, 458, 2, 8, 98⟩,
  ⟨1007, 480, 2, 8, 84⟩,
  ⟨1007, 481, 2, 8, 94⟩,
  ⟨1007, 482, 2, 10, 96⟩,
  ⟨1007, 484, 2, 10, 96⟩,
  ⟨1007, 488, 2, 8, 94⟩,
  ⟨1007, 512, 3, 3, 34⟩,
  ⟨1007, 513, 3, 3, 56⟩,
  ⟨1007, 514, 3, 5, 58⟩,
  ⟨1007, 516, 3, 5, 58⟩,
  ⟨1007, 517, 3, 5, 76⟩,
  ⟨1007, 520, 3, 3, 56⟩,
  ⟨1007, 521, 3, 5, 76⟩,
  ⟨1007, 522, 3, 5, 76⟩,
  ⟨1007, 544, 3, 5, 58⟩,
  ⟨1007, 545, 3, 5, 76⟩,
  ⟨1007, 546, 3, 7, 80⟩,
  ⟨1007, 548, 3, 7, 80⟩,
  ⟨1007, 549, 3, 7, 94⟩,
  ⟨1007, 552, 3, 5, 76⟩,
  ⟨1007, 553, 3, 6, 94⟩,
  ⟨1007, 554, 3, 7, 94⟩,
  ⟨1007, 576, 3, 5, 58⟩,
  ⟨1007, 577, 3, 5, 76⟩,
  ⟨1007, 578, 3, 7, 80⟩,
  ⟨1007, 580, 3, 7, 80⟩,
  ⟨1007, 581, 3, 7, 94⟩,
  ⟨1007, 584, 3, 5, 76⟩,
  ⟨1007, 585, 3, 6, 94⟩,
  ⟨1007, 586, 3, 7, 94⟩,
  ⟨1007, 608, 3, 7, 80⟩,
  ⟨1007, 609, 2, 8, 94⟩,
  ⟨1007, 610, 2, 8, 88⟩,
  ⟨1007, 612, 2, 8, 88⟩,
  ⟨1007, 613, 2, 8, 98⟩,
  ⟨1007, 616, 2, 8, 94⟩,
  ⟨1007, 617, 2, 8, 104⟩,
  ⟨1007, 618, 2, 8, 98⟩,
  ⟨1007, 640, 3, 5, 58⟩,
  ⟨1007, 641, 3, 5, 76⟩,
  ⟨1007, 642, 3, 7, 80⟩,
  ⟨1007, 644, 3, 7, 80⟩]

theorem erdos1011PriceS10A5L5Range1007J1Keys : erdos1011PriceS10A5L5Range1007J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1007J1Domain 1007 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1007J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1007J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1007J1 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 321 ≤ J ∧ J < 645)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1007J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1007J1Keys erdos1011PriceS10A5L5Range1007J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1007J1
