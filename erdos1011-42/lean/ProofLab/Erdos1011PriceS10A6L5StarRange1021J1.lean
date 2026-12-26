import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1021J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (321 ≤ J ∧ J < 641))
def erdos1011PriceS10A6L5StarRange1021J1Table : List Erdos1011PriceWitness := [
  ⟨1021, 321, 3, 5, 76⟩,
  ⟨1021, 324, 3, 5, 76⟩,
  ⟨1021, 325, 3, 6, 94⟩,
  ⟨1021, 328, 3, 7, 80⟩,
  ⟨1021, 329, 3, 7, 94⟩,
  ⟨1021, 336, 3, 7, 80⟩,
  ⟨1021, 340, 3, 7, 94⟩,
  ⟨1021, 352, 3, 7, 80⟩,
  ⟨1021, 353, 2, 8, 94⟩,
  ⟨1021, 356, 2, 8, 94⟩,
  ⟨1021, 357, 2, 8, 108⟩,
  ⟨1021, 360, 2, 8, 92⟩,
  ⟨1021, 361, 2, 10, 104⟩,
  ⟨1021, 368, 2, 8, 92⟩,
  ⟨1021, 372, 2, 10, 104⟩,
  ⟨1021, 384, 3, 5, 58⟩,
  ⟨1021, 385, 3, 5, 76⟩,
  ⟨1021, 388, 3, 5, 76⟩,
  ⟨1021, 389, 3, 6, 94⟩,
  ⟨1021, 392, 3, 7, 80⟩,
  ⟨1021, 393, 3, 7, 94⟩,
  ⟨1021, 400, 3, 7, 80⟩,
  ⟨1021, 404, 3, 7, 94⟩,
  ⟨1021, 416, 3, 7, 80⟩,
  ⟨1021, 417, 2, 8, 94⟩,
  ⟨1021, 420, 2, 8, 94⟩,
  ⟨1021, 421, 2, 8, 108⟩,
  ⟨1021, 424, 2, 8, 92⟩,
  ⟨1021, 425, 2, 10, 104⟩,
  ⟨1021, 432, 2, 8, 92⟩,
  ⟨1021, 436, 2, 10, 104⟩,
  ⟨1021, 448, 3, 7, 80⟩,
  ⟨1021, 449, 2, 8, 94⟩,
  ⟨1021, 452, 2, 8, 94⟩,
  ⟨1021, 453, 2, 8, 108⟩,
  ⟨1021, 456, 2, 8, 92⟩,
  ⟨1021, 457, 2, 10, 104⟩,
  ⟨1021, 464, 2, 8, 92⟩,
  ⟨1021, 468, 2, 10, 104⟩,
  ⟨1021, 480, 2, 8, 90⟩,
  ⟨1021, 481, 2, 10, 100⟩,
  ⟨1021, 484, 2, 10, 100⟩,
  ⟨1021, 485, 2, 10, 108⟩,
  ⟨1021, 488, 2, 10, 98⟩,
  ⟨1021, 489, 2, 10, 106⟩,
  ⟨1021, 496, 2, 10, 98⟩,
  ⟨1021, 500, 2, 10, 106⟩,
  ⟨1021, 512, 3, 3, 34⟩,
  ⟨1021, 513, 3, 3, 56⟩,
  ⟨1021, 516, 3, 3, 56⟩,
  ⟨1021, 517, 3, 5, 76⟩,
  ⟨1021, 520, 3, 5, 58⟩,
  ⟨1021, 521, 3, 5, 76⟩,
  ⟨1021, 528, 3, 5, 58⟩,
  ⟨1021, 532, 3, 5, 76⟩,
  ⟨1021, 544, 3, 5, 58⟩,
  ⟨1021, 545, 3, 5, 76⟩,
  ⟨1021, 548, 3, 5, 76⟩,
  ⟨1021, 549, 3, 6, 94⟩,
  ⟨1021, 552, 3, 7, 80⟩,
  ⟨1021, 553, 3, 7, 94⟩,
  ⟨1021, 560, 3, 7, 80⟩,
  ⟨1021, 564, 3, 7, 94⟩,
  ⟨1021, 576, 3, 5, 58⟩,
  ⟨1021, 577, 3, 5, 76⟩,
  ⟨1021, 580, 3, 5, 76⟩,
  ⟨1021, 581, 3, 6, 94⟩,
  ⟨1021, 584, 3, 7, 80⟩,
  ⟨1021, 585, 3, 7, 94⟩,
  ⟨1021, 592, 3, 7, 80⟩,
  ⟨1021, 596, 3, 7, 94⟩,
  ⟨1021, 608, 3, 7, 80⟩,
  ⟨1021, 609, 2, 8, 94⟩,
  ⟨1021, 612, 2, 8, 94⟩,
  ⟨1021, 613, 2, 8, 108⟩,
  ⟨1021, 616, 2, 8, 92⟩,
  ⟨1021, 617, 2, 10, 104⟩,
  ⟨1021, 624, 2, 8, 92⟩,
  ⟨1021, 628, 2, 10, 104⟩,
  ⟨1021, 640, 3, 5, 58⟩]

theorem erdos1011PriceS10A6L5StarRange1021J1Keys : erdos1011PriceS10A6L5StarRange1021J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1021J1Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1021J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1021J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1021J1 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 321 ≤ J ∧ J < 641)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1021J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1021J1Keys erdos1011PriceS10A6L5StarRange1021J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1021J1
