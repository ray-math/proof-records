import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1019J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 458))
def erdos1011PriceS10A6L7EdgeRange1019J0Table : List Erdos1011PriceWitness := [
  ⟨1019, 1, 3, 3, 34⟩,
  ⟨1019, 2, 3, 1, 33⟩,
  ⟨1019, 8, 3, 1, 33⟩,
  ⟨1019, 9, 3, 3, 56⟩,
  ⟨1019, 10, 3, 3, 56⟩,
  ⟨1019, 16, 3, 3, 34⟩,
  ⟨1019, 17, 3, 5, 58⟩,
  ⟨1019, 18, 3, 3, 56⟩,
  ⟨1019, 32, 3, 3, 34⟩,
  ⟨1019, 33, 3, 5, 58⟩,
  ⟨1019, 34, 3, 3, 56⟩,
  ⟨1019, 40, 3, 3, 56⟩,
  ⟨1019, 41, 3, 5, 76⟩,
  ⟨1019, 42, 3, 5, 76⟩,
  ⟨1019, 64, 3, 3, 34⟩,
  ⟨1019, 66, 3, 3, 56⟩,
  ⟨1019, 72, 3, 3, 56⟩,
  ⟨1019, 74, 3, 5, 76⟩,
  ⟨1019, 80, 3, 5, 58⟩,
  ⟨1019, 82, 3, 5, 76⟩,
  ⟨1019, 128, 3, 3, 34⟩,
  ⟨1019, 129, 3, 5, 58⟩,
  ⟨1019, 130, 3, 3, 56⟩,
  ⟨1019, 136, 3, 3, 56⟩,
  ⟨1019, 137, 3, 5, 76⟩,
  ⟨1019, 138, 3, 5, 76⟩,
  ⟨1019, 144, 3, 5, 58⟩,
  ⟨1019, 145, 3, 6, 80⟩,
  ⟨1019, 146, 3, 5, 76⟩,
  ⟨1019, 160, 3, 5, 58⟩,
  ⟨1019, 161, 3, 6, 80⟩,
  ⟨1019, 162, 3, 5, 76⟩,
  ⟨1019, 168, 3, 5, 76⟩,
  ⟨1019, 169, 3, 7, 94⟩,
  ⟨1019, 170, 3, 6, 93⟩,
  ⟨1019, 192, 3, 5, 58⟩,
  ⟨1019, 194, 3, 5, 76⟩,
  ⟨1019, 200, 3, 5, 76⟩,
  ⟨1019, 202, 3, 6, 93⟩,
  ⟨1019, 208, 3, 6, 80⟩,
  ⟨1019, 210, 3, 7, 94⟩,
  ⟨1019, 256, 3, 3, 34⟩,
  ⟨1019, 257, 3, 5, 58⟩,
  ⟨1019, 258, 3, 3, 56⟩,
  ⟨1019, 264, 3, 3, 56⟩,
  ⟨1019, 265, 3, 5, 76⟩,
  ⟨1019, 266, 3, 5, 76⟩,
  ⟨1019, 272, 3, 5, 58⟩,
  ⟨1019, 273, 3, 6, 80⟩,
  ⟨1019, 274, 3, 5, 76⟩,
  ⟨1019, 288, 3, 5, 58⟩,
  ⟨1019, 289, 3, 6, 80⟩,
  ⟨1019, 290, 3, 5, 76⟩,
  ⟨1019, 296, 3, 5, 76⟩,
  ⟨1019, 297, 3, 7, 94⟩,
  ⟨1019, 298, 3, 6, 93⟩,
  ⟨1019, 320, 3, 5, 58⟩,
  ⟨1019, 322, 3, 5, 76⟩,
  ⟨1019, 328, 3, 5, 76⟩,
  ⟨1019, 330, 3, 6, 93⟩,
  ⟨1019, 336, 3, 6, 80⟩,
  ⟨1019, 338, 3, 7, 94⟩,
  ⟨1019, 384, 3, 5, 58⟩,
  ⟨1019, 385, 2, 8, 78⟩,
  ⟨1019, 386, 3, 5, 76⟩,
  ⟨1019, 392, 3, 5, 76⟩,
  ⟨1019, 393, 2, 8, 90⟩,
  ⟨1019, 394, 3, 6, 94⟩,
  ⟨1019, 400, 2, 8, 78⟩,
  ⟨1019, 401, 2, 8, 86⟩,
  ⟨1019, 402, 2, 8, 90⟩,
  ⟨1019, 416, 3, 6, 80⟩,
  ⟨1019, 417, 2, 8, 90⟩,
  ⟨1019, 418, 2, 8, 94⟩,
  ⟨1019, 424, 2, 8, 94⟩,
  ⟨1019, 425, 2, 8, 102⟩,
  ⟨1019, 426, 2, 8, 106⟩,
  ⟨1019, 448, 3, 6, 80⟩,
  ⟨1019, 450, 2, 8, 94⟩,
  ⟨1019, 456, 2, 8, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1019J0Keys : erdos1011PriceS10A6L7EdgeRange1019J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1019J0Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1019J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1019J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1019J0 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 458)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1019J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1019J0Keys erdos1011PriceS10A6L7EdgeRange1019J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1019J0
