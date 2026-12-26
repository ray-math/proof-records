import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1021J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 456))
def erdos1011PriceS10A6L7EdgeRange1021J0Table : List Erdos1011PriceWitness := [
  ⟨1021, 1, 3, 1, 33⟩,
  ⟨1021, 4, 3, 1, 33⟩,
  ⟨1021, 5, 3, 3, 56⟩,
  ⟨1021, 8, 3, 3, 34⟩,
  ⟨1021, 9, 3, 3, 56⟩,
  ⟨1021, 16, 3, 3, 34⟩,
  ⟨1021, 17, 3, 3, 56⟩,
  ⟨1021, 20, 3, 3, 56⟩,
  ⟨1021, 21, 3, 5, 76⟩,
  ⟨1021, 32, 3, 3, 34⟩,
  ⟨1021, 33, 3, 3, 56⟩,
  ⟨1021, 36, 3, 3, 56⟩,
  ⟨1021, 37, 3, 5, 76⟩,
  ⟨1021, 40, 3, 5, 58⟩,
  ⟨1021, 41, 3, 5, 76⟩,
  ⟨1021, 64, 3, 3, 34⟩,
  ⟨1021, 68, 3, 3, 56⟩,
  ⟨1021, 72, 3, 5, 58⟩,
  ⟨1021, 80, 3, 5, 58⟩,
  ⟨1021, 84, 3, 5, 76⟩,
  ⟨1021, 128, 3, 3, 34⟩,
  ⟨1021, 129, 3, 3, 56⟩,
  ⟨1021, 132, 3, 3, 56⟩,
  ⟨1021, 133, 3, 5, 76⟩,
  ⟨1021, 136, 3, 5, 58⟩,
  ⟨1021, 137, 3, 5, 76⟩,
  ⟨1021, 144, 3, 5, 58⟩,
  ⟨1021, 145, 3, 5, 76⟩,
  ⟨1021, 148, 3, 5, 76⟩,
  ⟨1021, 149, 3, 6, 93⟩,
  ⟨1021, 160, 3, 5, 58⟩,
  ⟨1021, 161, 3, 5, 76⟩,
  ⟨1021, 164, 3, 5, 76⟩,
  ⟨1021, 165, 3, 6, 93⟩,
  ⟨1021, 168, 3, 6, 80⟩,
  ⟨1021, 169, 3, 7, 94⟩,
  ⟨1021, 192, 3, 5, 58⟩,
  ⟨1021, 196, 3, 5, 76⟩,
  ⟨1021, 200, 3, 6, 80⟩,
  ⟨1021, 208, 3, 6, 80⟩,
  ⟨1021, 212, 3, 7, 94⟩,
  ⟨1021, 256, 3, 3, 34⟩,
  ⟨1021, 257, 3, 3, 56⟩,
  ⟨1021, 260, 3, 3, 56⟩,
  ⟨1021, 261, 3, 5, 76⟩,
  ⟨1021, 264, 3, 5, 58⟩,
  ⟨1021, 265, 3, 5, 76⟩,
  ⟨1021, 272, 3, 5, 58⟩,
  ⟨1021, 273, 3, 5, 76⟩,
  ⟨1021, 276, 3, 5, 76⟩,
  ⟨1021, 277, 3, 6, 93⟩,
  ⟨1021, 288, 3, 5, 58⟩,
  ⟨1021, 289, 3, 5, 76⟩,
  ⟨1021, 292, 3, 5, 76⟩,
  ⟨1021, 293, 3, 6, 93⟩,
  ⟨1021, 296, 3, 6, 80⟩,
  ⟨1021, 297, 3, 7, 94⟩,
  ⟨1021, 320, 3, 5, 58⟩,
  ⟨1021, 324, 3, 5, 76⟩,
  ⟨1021, 328, 3, 6, 80⟩,
  ⟨1021, 336, 3, 6, 80⟩,
  ⟨1021, 340, 3, 7, 94⟩,
  ⟨1021, 384, 3, 5, 58⟩,
  ⟨1021, 385, 3, 5, 76⟩,
  ⟨1021, 388, 3, 5, 76⟩,
  ⟨1021, 389, 3, 6, 94⟩,
  ⟨1021, 392, 2, 8, 78⟩,
  ⟨1021, 393, 2, 8, 90⟩,
  ⟨1021, 400, 3, 6, 80⟩,
  ⟨1021, 401, 2, 8, 94⟩,
  ⟨1021, 404, 2, 8, 94⟩,
  ⟨1021, 405, 2, 8, 106⟩,
  ⟨1021, 416, 3, 6, 80⟩,
  ⟨1021, 417, 2, 8, 94⟩,
  ⟨1021, 420, 2, 8, 94⟩,
  ⟨1021, 421, 2, 8, 106⟩,
  ⟨1021, 424, 2, 8, 90⟩,
  ⟨1021, 425, 2, 8, 102⟩,
  ⟨1021, 448, 2, 8, 78⟩,
  ⟨1021, 452, 2, 8, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange1021J0Keys : erdos1011PriceS10A6L7EdgeRange1021J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1021J0Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1021J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1021J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1021J0 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 456)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1021J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1021J0Keys erdos1011PriceS10A6L7EdgeRange1021J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1021J0
