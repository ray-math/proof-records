import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1019J1Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (321 ≤ J ∧ J < 641))
def erdos1011PriceS10A7L5EdgeRange1019J1Table : List Erdos1011PriceWitness := [
  ⟨1019, 321, 3, 7, 80⟩,
  ⟨1019, 322, 3, 5, 76⟩,
  ⟨1019, 328, 3, 5, 76⟩,
  ⟨1019, 329, 3, 7, 94⟩,
  ⟨1019, 330, 3, 6, 94⟩,
  ⟨1019, 336, 3, 7, 80⟩,
  ⟨1019, 338, 3, 7, 94⟩,
  ⟨1019, 352, 3, 7, 80⟩,
  ⟨1019, 353, 2, 8, 94⟩,
  ⟨1019, 354, 2, 8, 94⟩,
  ⟨1019, 360, 2, 8, 94⟩,
  ⟨1019, 361, 2, 10, 104⟩,
  ⟨1019, 362, 3, 8, 108⟩,
  ⟨1019, 368, 2, 8, 94⟩,
  ⟨1019, 370, 2, 10, 104⟩,
  ⟨1019, 384, 3, 5, 58⟩,
  ⟨1019, 385, 3, 7, 80⟩,
  ⟨1019, 386, 3, 5, 76⟩,
  ⟨1019, 392, 3, 5, 76⟩,
  ⟨1019, 393, 3, 7, 94⟩,
  ⟨1019, 394, 3, 6, 94⟩,
  ⟨1019, 400, 3, 7, 80⟩,
  ⟨1019, 402, 3, 7, 94⟩,
  ⟨1019, 416, 3, 7, 80⟩,
  ⟨1019, 417, 2, 8, 94⟩,
  ⟨1019, 418, 2, 8, 94⟩,
  ⟨1019, 424, 2, 8, 94⟩,
  ⟨1019, 425, 2, 10, 104⟩,
  ⟨1019, 426, 3, 8, 108⟩,
  ⟨1019, 432, 2, 8, 94⟩,
  ⟨1019, 434, 2, 10, 104⟩,
  ⟨1019, 448, 3, 7, 80⟩,
  ⟨1019, 449, 2, 8, 94⟩,
  ⟨1019, 450, 2, 8, 94⟩,
  ⟨1019, 456, 2, 8, 94⟩,
  ⟨1019, 457, 2, 10, 104⟩,
  ⟨1019, 458, 3, 8, 108⟩,
  ⟨1019, 464, 2, 8, 94⟩,
  ⟨1019, 466, 2, 10, 104⟩,
  ⟨1019, 480, 2, 10, 90⟩,
  ⟨1019, 481, 2, 10, 100⟩,
  ⟨1019, 482, 2, 10, 100⟩,
  ⟨1019, 488, 2, 10, 100⟩,
  ⟨1019, 489, 2, 10, 110⟩,
  ⟨1019, 490, 2, 10, 110⟩,
  ⟨1019, 496, 2, 10, 100⟩,
  ⟨1019, 498, 2, 10, 110⟩,
  ⟨1019, 512, 3, 3, 34⟩,
  ⟨1019, 513, 3, 5, 58⟩,
  ⟨1019, 514, 3, 3, 56⟩,
  ⟨1019, 520, 3, 3, 56⟩,
  ⟨1019, 521, 3, 5, 76⟩,
  ⟨1019, 522, 3, 5, 76⟩,
  ⟨1019, 528, 3, 5, 58⟩,
  ⟨1019, 530, 3, 5, 76⟩,
  ⟨1019, 544, 3, 5, 58⟩,
  ⟨1019, 545, 3, 7, 80⟩,
  ⟨1019, 546, 3, 5, 76⟩,
  ⟨1019, 552, 3, 5, 76⟩,
  ⟨1019, 553, 3, 7, 94⟩,
  ⟨1019, 554, 3, 6, 94⟩,
  ⟨1019, 560, 3, 7, 80⟩,
  ⟨1019, 562, 3, 7, 94⟩,
  ⟨1019, 576, 3, 5, 58⟩,
  ⟨1019, 577, 3, 7, 80⟩,
  ⟨1019, 578, 3, 5, 76⟩,
  ⟨1019, 584, 3, 5, 76⟩,
  ⟨1019, 585, 3, 7, 94⟩,
  ⟨1019, 586, 3, 6, 94⟩,
  ⟨1019, 592, 3, 7, 80⟩,
  ⟨1019, 594, 3, 7, 94⟩,
  ⟨1019, 608, 3, 7, 80⟩,
  ⟨1019, 609, 2, 8, 94⟩,
  ⟨1019, 610, 2, 8, 94⟩,
  ⟨1019, 616, 2, 8, 94⟩,
  ⟨1019, 617, 2, 10, 104⟩,
  ⟨1019, 618, 3, 8, 108⟩,
  ⟨1019, 624, 2, 8, 94⟩,
  ⟨1019, 626, 2, 10, 104⟩,
  ⟨1019, 640, 3, 5, 58⟩]

theorem erdos1011PriceS10A7L5EdgeRange1019J1Keys : erdos1011PriceS10A7L5EdgeRange1019J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1019J1Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1019J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1019J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1019J1 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 321 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1019J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1019J1Keys erdos1011PriceS10A7L5EdgeRange1019J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1019J1
