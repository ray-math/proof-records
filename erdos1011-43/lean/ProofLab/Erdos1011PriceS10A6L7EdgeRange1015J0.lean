import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange1015J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A6L7EdgeRange1015J0Table : List Erdos1011PriceWitness := [
  ⟨1015, 1, 3, 3, 34⟩,
  ⟨1015, 2, 3, 3, 34⟩,
  ⟨1015, 4, 3, 1, 33⟩,
  ⟨1015, 5, 3, 3, 56⟩,
  ⟨1015, 16, 3, 1, 33⟩,
  ⟨1015, 17, 3, 3, 56⟩,
  ⟨1015, 18, 3, 3, 56⟩,
  ⟨1015, 20, 3, 3, 56⟩,
  ⟨1015, 21, 3, 5, 76⟩,
  ⟨1015, 32, 3, 3, 34⟩,
  ⟨1015, 33, 3, 5, 58⟩,
  ⟨1015, 34, 3, 5, 58⟩,
  ⟨1015, 36, 3, 3, 56⟩,
  ⟨1015, 37, 3, 5, 76⟩,
  ⟨1015, 64, 3, 3, 34⟩,
  ⟨1015, 66, 3, 5, 58⟩,
  ⟨1015, 68, 3, 3, 56⟩,
  ⟨1015, 80, 3, 3, 56⟩,
  ⟨1015, 82, 3, 5, 76⟩,
  ⟨1015, 84, 3, 5, 76⟩,
  ⟨1015, 128, 3, 3, 34⟩,
  ⟨1015, 129, 3, 5, 58⟩,
  ⟨1015, 130, 3, 5, 58⟩,
  ⟨1015, 132, 3, 3, 56⟩,
  ⟨1015, 133, 3, 5, 76⟩,
  ⟨1015, 144, 3, 3, 56⟩,
  ⟨1015, 145, 3, 5, 76⟩,
  ⟨1015, 146, 3, 5, 76⟩,
  ⟨1015, 148, 3, 5, 76⟩,
  ⟨1015, 149, 3, 6, 93⟩,
  ⟨1015, 160, 3, 5, 58⟩,
  ⟨1015, 161, 3, 6, 80⟩,
  ⟨1015, 162, 3, 6, 80⟩,
  ⟨1015, 164, 3, 5, 76⟩,
  ⟨1015, 165, 3, 7, 94⟩,
  ⟨1015, 192, 3, 5, 58⟩,
  ⟨1015, 194, 3, 6, 80⟩,
  ⟨1015, 196, 3, 5, 76⟩,
  ⟨1015, 208, 3, 5, 76⟩,
  ⟨1015, 210, 3, 7, 94⟩,
  ⟨1015, 212, 3, 6, 93⟩,
  ⟨1015, 256, 3, 3, 34⟩,
  ⟨1015, 257, 3, 5, 58⟩,
  ⟨1015, 258, 3, 5, 58⟩,
  ⟨1015, 260, 3, 3, 56⟩,
  ⟨1015, 261, 3, 5, 76⟩,
  ⟨1015, 272, 3, 3, 56⟩,
  ⟨1015, 273, 3, 5, 76⟩,
  ⟨1015, 274, 3, 5, 76⟩,
  ⟨1015, 276, 3, 5, 76⟩,
  ⟨1015, 277, 3, 6, 93⟩,
  ⟨1015, 288, 3, 5, 58⟩,
  ⟨1015, 289, 3, 6, 80⟩,
  ⟨1015, 290, 3, 6, 80⟩,
  ⟨1015, 292, 3, 5, 76⟩,
  ⟨1015, 293, 3, 7, 94⟩,
  ⟨1015, 320, 3, 5, 58⟩,
  ⟨1015, 322, 3, 6, 80⟩,
  ⟨1015, 324, 3, 5, 76⟩,
  ⟨1015, 336, 3, 5, 76⟩,
  ⟨1015, 338, 3, 7, 94⟩,
  ⟨1015, 340, 3, 6, 93⟩,
  ⟨1015, 384, 3, 5, 58⟩,
  ⟨1015, 385, 3, 6, 80⟩,
  ⟨1015, 386, 2, 8, 78⟩,
  ⟨1015, 388, 3, 5, 76⟩,
  ⟨1015, 389, 2, 8, 94⟩,
  ⟨1015, 400, 3, 5, 76⟩,
  ⟨1015, 401, 2, 8, 94⟩,
  ⟨1015, 402, 2, 8, 90⟩,
  ⟨1015, 404, 3, 6, 94⟩,
  ⟨1015, 405, 2, 8, 106⟩,
  ⟨1015, 416, 2, 8, 78⟩,
  ⟨1015, 417, 2, 8, 90⟩,
  ⟨1015, 418, 2, 8, 86⟩,
  ⟨1015, 420, 2, 8, 90⟩,
  ⟨1015, 421, 2, 8, 102⟩,
  ⟨1015, 448, 3, 6, 80⟩,
  ⟨1015, 450, 2, 8, 90⟩,
  ⟨1015, 452, 2, 8, 94⟩]

theorem erdos1011PriceS10A6L7EdgeRange1015J0Keys : erdos1011PriceS10A6L7EdgeRange1015J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange1015J0Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange1015J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange1015J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange1015J0 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange1015J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange1015J0Keys erdos1011PriceS10A6L7EdgeRange1015J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange1015J0
