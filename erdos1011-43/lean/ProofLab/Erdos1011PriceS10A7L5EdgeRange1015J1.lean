import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1015J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (321 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange1015J1Table : List Erdos1011PriceWitness := [
  ⟨1015, 321, 3, 7, 80⟩,
  ⟨1015, 322, 3, 7, 80⟩,
  ⟨1015, 324, 3, 5, 76⟩,
  ⟨1015, 325, 3, 7, 94⟩,
  ⟨1015, 336, 3, 5, 76⟩,
  ⟨1015, 338, 3, 7, 94⟩,
  ⟨1015, 340, 3, 6, 94⟩,
  ⟨1015, 352, 3, 7, 80⟩,
  ⟨1015, 353, 2, 8, 94⟩,
  ⟨1015, 354, 2, 8, 94⟩,
  ⟨1015, 356, 2, 8, 94⟩,
  ⟨1015, 357, 2, 10, 104⟩,
  ⟨1015, 368, 2, 8, 94⟩,
  ⟨1015, 370, 2, 10, 104⟩,
  ⟨1015, 372, 3, 8, 108⟩,
  ⟨1015, 384, 3, 5, 58⟩,
  ⟨1015, 385, 3, 7, 80⟩,
  ⟨1015, 386, 3, 7, 80⟩,
  ⟨1015, 388, 3, 5, 76⟩,
  ⟨1015, 389, 3, 7, 94⟩,
  ⟨1015, 400, 3, 5, 76⟩,
  ⟨1015, 402, 3, 7, 94⟩,
  ⟨1015, 404, 3, 6, 94⟩,
  ⟨1015, 416, 3, 7, 80⟩,
  ⟨1015, 417, 2, 8, 94⟩,
  ⟨1015, 418, 2, 8, 94⟩,
  ⟨1015, 420, 2, 8, 94⟩,
  ⟨1015, 421, 2, 10, 104⟩,
  ⟨1015, 432, 2, 8, 94⟩,
  ⟨1015, 434, 2, 10, 104⟩,
  ⟨1015, 436, 3, 8, 108⟩,
  ⟨1015, 448, 3, 7, 80⟩,
  ⟨1015, 449, 2, 8, 94⟩,
  ⟨1015, 450, 2, 8, 94⟩,
  ⟨1015, 452, 2, 8, 94⟩,
  ⟨1015, 453, 2, 10, 104⟩,
  ⟨1015, 464, 2, 8, 94⟩,
  ⟨1015, 466, 2, 10, 104⟩,
  ⟨1015, 468, 3, 8, 108⟩,
  ⟨1015, 480, 2, 10, 90⟩,
  ⟨1015, 481, 2, 10, 100⟩,
  ⟨1015, 482, 2, 10, 100⟩,
  ⟨1015, 484, 2, 10, 100⟩,
  ⟨1015, 485, 2, 10, 110⟩,
  ⟨1015, 496, 2, 10, 100⟩,
  ⟨1015, 498, 2, 10, 110⟩,
  ⟨1015, 500, 2, 10, 110⟩,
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
  ⟨1015, 609, 2, 8, 94⟩,
  ⟨1015, 610, 2, 8, 94⟩,
  ⟨1015, 612, 2, 8, 94⟩,
  ⟨1015, 613, 2, 10, 104⟩,
  ⟨1015, 624, 2, 8, 94⟩,
  ⟨1015, 626, 2, 10, 104⟩,
  ⟨1015, 628, 3, 8, 108⟩,
  ⟨1015, 640, 3, 5, 58⟩]

theorem erdos1011PriceS10A7L5EdgeRange1015J1Keys : erdos1011PriceS10A7L5EdgeRange1015J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1015J1Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1015J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1015J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1015J1 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 321 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1015J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1015J1Keys erdos1011PriceS10A7L5EdgeRange1015J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1015J1
