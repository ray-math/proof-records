import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange959J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 424))
def erdos1011PriceS10A6L7EdgeRange959J0Table : List Erdos1011PriceWitness := [
  ⟨959, 1, 3, 1, 33⟩,
  ⟨959, 2, 3, 3, 34⟩,
  ⟨959, 4, 3, 3, 34⟩,
  ⟨959, 5, 3, 3, 56⟩,
  ⟨959, 8, 3, 3, 34⟩,
  ⟨959, 9, 3, 3, 56⟩,
  ⟨959, 10, 3, 5, 58⟩,
  ⟨959, 16, 3, 3, 34⟩,
  ⟨959, 17, 3, 3, 56⟩,
  ⟨959, 18, 3, 5, 58⟩,
  ⟨959, 20, 3, 5, 58⟩,
  ⟨959, 21, 3, 5, 76⟩,
  ⟨959, 32, 3, 1, 33⟩,
  ⟨959, 33, 3, 3, 56⟩,
  ⟨959, 34, 3, 3, 56⟩,
  ⟨959, 36, 3, 3, 56⟩,
  ⟨959, 37, 3, 5, 76⟩,
  ⟨959, 40, 3, 3, 56⟩,
  ⟨959, 41, 3, 5, 76⟩,
  ⟨959, 42, 3, 5, 76⟩,
  ⟨959, 128, 3, 3, 34⟩,
  ⟨959, 129, 3, 3, 56⟩,
  ⟨959, 130, 3, 5, 58⟩,
  ⟨959, 132, 3, 5, 58⟩,
  ⟨959, 133, 3, 5, 76⟩,
  ⟨959, 136, 3, 5, 58⟩,
  ⟨959, 137, 3, 5, 76⟩,
  ⟨959, 138, 3, 6, 80⟩,
  ⟨959, 144, 3, 5, 58⟩,
  ⟨959, 145, 3, 5, 76⟩,
  ⟨959, 146, 3, 6, 80⟩,
  ⟨959, 148, 3, 6, 80⟩,
  ⟨959, 149, 3, 7, 94⟩,
  ⟨959, 160, 3, 3, 56⟩,
  ⟨959, 161, 3, 5, 76⟩,
  ⟨959, 162, 3, 5, 76⟩,
  ⟨959, 164, 3, 5, 76⟩,
  ⟨959, 165, 3, 6, 93⟩,
  ⟨959, 168, 3, 5, 76⟩,
  ⟨959, 169, 3, 6, 93⟩,
  ⟨959, 170, 3, 7, 94⟩,
  ⟨959, 256, 3, 3, 34⟩,
  ⟨959, 257, 3, 3, 56⟩,
  ⟨959, 258, 3, 5, 58⟩,
  ⟨959, 260, 3, 5, 58⟩,
  ⟨959, 261, 3, 5, 76⟩,
  ⟨959, 264, 3, 5, 58⟩,
  ⟨959, 265, 3, 5, 76⟩,
  ⟨959, 266, 3, 6, 80⟩,
  ⟨959, 272, 3, 5, 58⟩,
  ⟨959, 273, 3, 5, 76⟩,
  ⟨959, 274, 3, 6, 80⟩,
  ⟨959, 276, 3, 6, 80⟩,
  ⟨959, 277, 3, 7, 94⟩,
  ⟨959, 288, 3, 3, 56⟩,
  ⟨959, 289, 3, 5, 76⟩,
  ⟨959, 290, 3, 5, 76⟩,
  ⟨959, 292, 3, 5, 76⟩,
  ⟨959, 293, 3, 6, 93⟩,
  ⟨959, 296, 3, 5, 76⟩,
  ⟨959, 297, 3, 6, 93⟩,
  ⟨959, 298, 3, 7, 94⟩,
  ⟨959, 384, 3, 5, 58⟩,
  ⟨959, 385, 3, 5, 76⟩,
  ⟨959, 386, 2, 8, 78⟩,
  ⟨959, 388, 3, 6, 80⟩,
  ⟨959, 389, 2, 8, 94⟩,
  ⟨959, 392, 3, 6, 80⟩,
  ⟨959, 393, 2, 8, 94⟩,
  ⟨959, 394, 2, 8, 90⟩,
  ⟨959, 400, 2, 8, 78⟩,
  ⟨959, 401, 2, 8, 90⟩,
  ⟨959, 402, 2, 8, 86⟩,
  ⟨959, 404, 2, 8, 90⟩,
  ⟨959, 405, 2, 8, 102⟩,
  ⟨959, 416, 3, 5, 76⟩,
  ⟨959, 417, 3, 6, 94⟩,
  ⟨959, 418, 2, 8, 90⟩,
  ⟨959, 420, 2, 8, 94⟩,
  ⟨959, 421, 2, 8, 106⟩]

theorem erdos1011PriceS10A6L7EdgeRange959J0Keys : erdos1011PriceS10A6L7EdgeRange959J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange959J0Domain 959 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange959J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange959J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange959J0 {R J : Nat}
    (hR : 959 ≤ R ∧ R < 960) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 424)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange959J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange959J0Keys erdos1011PriceS10A6L7EdgeRange959J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange959J0
