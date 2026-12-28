import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1022J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A6L7EdgeRange1022J0Table : List Erdos1011PriceWitness := [
  ⟨1022, 2, 3, 1, 33⟩,
  ⟨1022, 4, 3, 3, 34⟩,
  ⟨1022, 8, 3, 3, 34⟩,
  ⟨1022, 10, 3, 3, 56⟩,
  ⟨1022, 16, 3, 3, 34⟩,
  ⟨1022, 18, 3, 3, 56⟩,
  ⟨1022, 20, 3, 5, 58⟩,
  ⟨1022, 32, 3, 3, 34⟩,
  ⟨1022, 34, 3, 3, 56⟩,
  ⟨1022, 36, 3, 5, 58⟩,
  ⟨1022, 40, 3, 5, 58⟩,
  ⟨1022, 42, 3, 5, 76⟩,
  ⟨1022, 64, 3, 1, 33⟩,
  ⟨1022, 66, 3, 3, 56⟩,
  ⟨1022, 68, 3, 3, 56⟩,
  ⟨1022, 72, 3, 3, 56⟩,
  ⟨1022, 74, 3, 5, 76⟩,
  ⟨1022, 80, 3, 3, 56⟩,
  ⟨1022, 82, 3, 5, 76⟩,
  ⟨1022, 84, 3, 5, 76⟩,
  ⟨1022, 128, 3, 3, 34⟩,
  ⟨1022, 130, 3, 3, 56⟩,
  ⟨1022, 132, 3, 5, 58⟩,
  ⟨1022, 136, 3, 5, 58⟩,
  ⟨1022, 138, 3, 5, 76⟩,
  ⟨1022, 144, 3, 5, 58⟩,
  ⟨1022, 146, 3, 5, 76⟩,
  ⟨1022, 148, 3, 6, 80⟩,
  ⟨1022, 160, 3, 5, 58⟩,
  ⟨1022, 162, 3, 5, 76⟩,
  ⟨1022, 164, 3, 6, 80⟩,
  ⟨1022, 168, 3, 6, 80⟩,
  ⟨1022, 170, 3, 7, 94⟩,
  ⟨1022, 192, 3, 3, 56⟩,
  ⟨1022, 194, 3, 5, 76⟩,
  ⟨1022, 196, 3, 5, 76⟩,
  ⟨1022, 200, 3, 5, 76⟩,
  ⟨1022, 202, 3, 6, 93⟩,
  ⟨1022, 208, 3, 5, 76⟩,
  ⟨1022, 210, 3, 6, 93⟩,
  ⟨1022, 212, 3, 7, 94⟩,
  ⟨1022, 256, 3, 3, 34⟩,
  ⟨1022, 258, 3, 3, 56⟩,
  ⟨1022, 260, 3, 5, 58⟩,
  ⟨1022, 264, 3, 5, 58⟩,
  ⟨1022, 266, 3, 5, 76⟩,
  ⟨1022, 272, 3, 5, 58⟩,
  ⟨1022, 274, 3, 5, 76⟩,
  ⟨1022, 276, 3, 6, 80⟩,
  ⟨1022, 288, 3, 5, 58⟩,
  ⟨1022, 290, 3, 5, 76⟩,
  ⟨1022, 292, 3, 6, 80⟩,
  ⟨1022, 296, 3, 6, 80⟩,
  ⟨1022, 298, 3, 7, 94⟩,
  ⟨1022, 320, 3, 3, 56⟩,
  ⟨1022, 322, 3, 5, 76⟩,
  ⟨1022, 324, 3, 5, 76⟩,
  ⟨1022, 328, 3, 5, 76⟩,
  ⟨1022, 330, 3, 6, 93⟩,
  ⟨1022, 336, 3, 5, 76⟩,
  ⟨1022, 338, 3, 6, 93⟩,
  ⟨1022, 340, 3, 7, 94⟩,
  ⟨1022, 384, 3, 5, 58⟩,
  ⟨1022, 386, 3, 5, 76⟩,
  ⟨1022, 388, 2, 8, 78⟩,
  ⟨1022, 392, 3, 6, 80⟩,
  ⟨1022, 394, 2, 8, 94⟩,
  ⟨1022, 400, 3, 6, 80⟩,
  ⟨1022, 402, 2, 8, 94⟩,
  ⟨1022, 404, 2, 8, 90⟩,
  ⟨1022, 416, 2, 8, 78⟩,
  ⟨1022, 418, 2, 8, 90⟩,
  ⟨1022, 420, 2, 8, 86⟩,
  ⟨1022, 424, 2, 8, 90⟩,
  ⟨1022, 426, 2, 8, 102⟩,
  ⟨1022, 448, 3, 5, 76⟩,
  ⟨1022, 450, 3, 6, 94⟩,
  ⟨1022, 452, 2, 8, 90⟩,
  ⟨1022, 456, 2, 8, 94⟩,
  ⟨1022, 458, 2, 8, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange1022J0Keys : erdos1011PriceS10A6L7EdgeRange1022J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1022J0Domain 1022 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1022J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1022J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1022J0 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1022J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1022J0Keys erdos1011PriceS10A6L7EdgeRange1022J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1022J0
