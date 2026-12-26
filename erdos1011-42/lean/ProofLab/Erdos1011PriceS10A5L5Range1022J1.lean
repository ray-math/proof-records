import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range1022J1Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (322 ≤ J ∧ J < 650))
def erdos1011PriceS10A5L5Range1022J1Table : List Erdos1011PriceWitness := [
  ⟨1022, 322, 3, 5, 76⟩,
  ⟨1022, 324, 3, 7, 80⟩,
  ⟨1022, 328, 3, 7, 80⟩,
  ⟨1022, 330, 3, 7, 94⟩,
  ⟨1022, 336, 3, 5, 76⟩,
  ⟨1022, 338, 3, 6, 94⟩,
  ⟨1022, 340, 3, 7, 94⟩,
  ⟨1022, 352, 3, 7, 80⟩,
  ⟨1022, 354, 2, 8, 94⟩,
  ⟨1022, 356, 2, 8, 88⟩,
  ⟨1022, 360, 2, 8, 88⟩,
  ⟨1022, 362, 2, 8, 98⟩,
  ⟨1022, 368, 2, 8, 94⟩,
  ⟨1022, 370, 2, 8, 104⟩,
  ⟨1022, 372, 2, 8, 98⟩,
  ⟨1022, 384, 3, 5, 58⟩,
  ⟨1022, 386, 3, 5, 76⟩,
  ⟨1022, 388, 3, 7, 80⟩,
  ⟨1022, 392, 3, 7, 80⟩,
  ⟨1022, 394, 3, 7, 94⟩,
  ⟨1022, 400, 3, 5, 76⟩,
  ⟨1022, 402, 3, 6, 94⟩,
  ⟨1022, 404, 3, 7, 94⟩,
  ⟨1022, 416, 3, 7, 80⟩,
  ⟨1022, 418, 2, 8, 94⟩,
  ⟨1022, 420, 2, 8, 88⟩,
  ⟨1022, 424, 2, 8, 88⟩,
  ⟨1022, 426, 2, 8, 98⟩,
  ⟨1022, 432, 2, 8, 94⟩,
  ⟨1022, 434, 2, 8, 104⟩,
  ⟨1022, 436, 2, 8, 98⟩,
  ⟨1022, 448, 3, 7, 80⟩,
  ⟨1022, 450, 2, 8, 94⟩,
  ⟨1022, 452, 2, 8, 88⟩,
  ⟨1022, 456, 2, 8, 88⟩,
  ⟨1022, 458, 2, 8, 98⟩,
  ⟨1022, 464, 2, 8, 94⟩,
  ⟨1022, 466, 2, 8, 104⟩,
  ⟨1022, 468, 2, 8, 98⟩,
  ⟨1022, 480, 2, 8, 84⟩,
  ⟨1022, 482, 2, 8, 94⟩,
  ⟨1022, 484, 2, 10, 96⟩,
  ⟨1022, 488, 2, 10, 96⟩,
  ⟨1022, 496, 2, 8, 94⟩,
  ⟨1022, 512, 3, 3, 34⟩,
  ⟨1022, 514, 3, 3, 56⟩,
  ⟨1022, 516, 3, 5, 58⟩,
  ⟨1022, 520, 3, 5, 58⟩,
  ⟨1022, 522, 3, 5, 76⟩,
  ⟨1022, 528, 3, 3, 56⟩,
  ⟨1022, 530, 3, 5, 76⟩,
  ⟨1022, 532, 3, 5, 76⟩,
  ⟨1022, 544, 3, 5, 58⟩,
  ⟨1022, 546, 3, 5, 76⟩,
  ⟨1022, 548, 3, 7, 80⟩,
  ⟨1022, 552, 3, 7, 80⟩,
  ⟨1022, 554, 3, 7, 94⟩,
  ⟨1022, 560, 3, 5, 76⟩,
  ⟨1022, 562, 3, 6, 94⟩,
  ⟨1022, 564, 3, 7, 94⟩,
  ⟨1022, 576, 3, 5, 58⟩,
  ⟨1022, 578, 3, 5, 76⟩,
  ⟨1022, 580, 3, 7, 80⟩,
  ⟨1022, 584, 3, 7, 80⟩,
  ⟨1022, 586, 3, 7, 94⟩,
  ⟨1022, 592, 3, 5, 76⟩,
  ⟨1022, 594, 3, 6, 94⟩,
  ⟨1022, 596, 3, 7, 94⟩,
  ⟨1022, 608, 3, 7, 80⟩,
  ⟨1022, 610, 2, 8, 94⟩,
  ⟨1022, 612, 2, 8, 88⟩,
  ⟨1022, 616, 2, 8, 88⟩,
  ⟨1022, 618, 2, 8, 98⟩,
  ⟨1022, 624, 2, 8, 94⟩,
  ⟨1022, 626, 2, 8, 104⟩,
  ⟨1022, 628, 2, 8, 98⟩,
  ⟨1022, 640, 3, 5, 58⟩,
  ⟨1022, 642, 3, 5, 76⟩,
  ⟨1022, 644, 3, 7, 80⟩,
  ⟨1022, 648, 3, 7, 80⟩]

theorem erdos1011PriceS10A5L5Range1022J1Keys : erdos1011PriceS10A5L5Range1022J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range1022J1Domain 1022 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range1022J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range1022J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range1022J1 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hJrange : 322 ≤ J ∧ J < 650)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJdom : J ∈ erdos1011PriceS10A5L5Range1022J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range1022J1Keys erdos1011PriceS10A5L5Range1022J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range1022J1
