import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange991J0Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 464))
def erdos1011PriceS10A6L7EdgeRange991J0Table : List Erdos1011PriceWitness := [
  ⟨991, 1, 3, 3, 34⟩,
  ⟨991, 2, 3, 3, 34⟩,
  ⟨991, 4, 3, 3, 34⟩,
  ⟨991, 5, 3, 5, 58⟩,
  ⟨991, 8, 3, 3, 34⟩,
  ⟨991, 9, 3, 5, 58⟩,
  ⟨991, 10, 3, 5, 58⟩,
  ⟨991, 16, 3, 1, 33⟩,
  ⟨991, 17, 3, 3, 56⟩,
  ⟨991, 18, 3, 3, 56⟩,
  ⟨991, 20, 3, 3, 56⟩,
  ⟨991, 21, 3, 5, 76⟩,
  ⟨991, 64, 3, 1, 33⟩,
  ⟨991, 66, 3, 3, 56⟩,
  ⟨991, 68, 3, 3, 56⟩,
  ⟨991, 72, 3, 3, 56⟩,
  ⟨991, 74, 3, 5, 76⟩,
  ⟨991, 80, 3, 3, 56⟩,
  ⟨991, 82, 3, 5, 76⟩,
  ⟨991, 84, 3, 5, 76⟩,
  ⟨991, 128, 3, 3, 34⟩,
  ⟨991, 129, 3, 5, 58⟩,
  ⟨991, 130, 3, 5, 58⟩,
  ⟨991, 132, 3, 5, 58⟩,
  ⟨991, 133, 3, 6, 80⟩,
  ⟨991, 136, 3, 5, 58⟩,
  ⟨991, 137, 3, 6, 80⟩,
  ⟨991, 138, 3, 6, 80⟩,
  ⟨991, 144, 3, 3, 56⟩,
  ⟨991, 145, 3, 5, 76⟩,
  ⟨991, 146, 3, 5, 76⟩,
  ⟨991, 148, 3, 5, 76⟩,
  ⟨991, 149, 3, 7, 94⟩,
  ⟨991, 192, 3, 3, 56⟩,
  ⟨991, 194, 3, 5, 76⟩,
  ⟨991, 196, 3, 5, 76⟩,
  ⟨991, 200, 3, 5, 76⟩,
  ⟨991, 202, 3, 7, 94⟩,
  ⟨991, 208, 3, 5, 76⟩,
  ⟨991, 210, 3, 6, 93⟩,
  ⟨991, 212, 3, 6, 93⟩,
  ⟨991, 256, 3, 3, 34⟩,
  ⟨991, 257, 3, 5, 58⟩,
  ⟨991, 258, 3, 5, 58⟩,
  ⟨991, 260, 3, 5, 58⟩,
  ⟨991, 261, 3, 6, 80⟩,
  ⟨991, 264, 3, 5, 58⟩,
  ⟨991, 265, 3, 6, 80⟩,
  ⟨991, 266, 3, 6, 80⟩,
  ⟨991, 272, 3, 3, 56⟩,
  ⟨991, 273, 3, 5, 76⟩,
  ⟨991, 274, 3, 5, 76⟩,
  ⟨991, 276, 3, 5, 76⟩,
  ⟨991, 277, 3, 7, 94⟩,
  ⟨991, 320, 3, 3, 56⟩,
  ⟨991, 322, 3, 5, 76⟩,
  ⟨991, 324, 3, 5, 76⟩,
  ⟨991, 328, 3, 5, 76⟩,
  ⟨991, 330, 3, 7, 94⟩,
  ⟨991, 336, 3, 5, 76⟩,
  ⟨991, 338, 3, 6, 93⟩,
  ⟨991, 340, 3, 6, 93⟩,
  ⟨991, 384, 3, 5, 58⟩,
  ⟨991, 385, 2, 8, 78⟩,
  ⟨991, 386, 3, 6, 80⟩,
  ⟨991, 388, 3, 6, 80⟩,
  ⟨991, 389, 2, 8, 90⟩,
  ⟨991, 392, 2, 8, 78⟩,
  ⟨991, 393, 2, 8, 86⟩,
  ⟨991, 394, 2, 8, 90⟩,
  ⟨991, 400, 3, 5, 76⟩,
  ⟨991, 401, 2, 8, 90⟩,
  ⟨991, 402, 2, 8, 94⟩,
  ⟨991, 404, 2, 8, 94⟩,
  ⟨991, 405, 2, 8, 102⟩,
  ⟨991, 448, 3, 5, 76⟩,
  ⟨991, 450, 2, 8, 94⟩,
  ⟨991, 452, 2, 8, 94⟩,
  ⟨991, 456, 2, 8, 90⟩,
  ⟨991, 458, 2, 8, 102⟩]

theorem erdos1011PriceS10A6L7EdgeRange991J0Keys : erdos1011PriceS10A6L7EdgeRange991J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange991J0Domain 991 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange991J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange991J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange991J0 {R J : Nat}
    (hR : 991 ≤ R ∧ R < 992) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hJrange : 0 ≤ J ∧ J < 464)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange991J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange991J0Keys erdos1011PriceS10A6L7EdgeRange991J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange991J0
