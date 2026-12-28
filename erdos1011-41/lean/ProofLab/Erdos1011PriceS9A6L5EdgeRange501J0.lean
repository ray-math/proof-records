import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange501J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS9A6L5EdgeRange501J0Table : List Erdos1011PriceWitness := [
  ⟨501, 1, 4, 2, 36⟩,
  ⟨501, 4, 4, 0, 34⟩,
  ⟨501, 5, 4, 2, 56⟩,
  ⟨501, 16, 4, 2, 36⟩,
  ⟨501, 20, 4, 2, 56⟩,
  ⟨501, 32, 4, 4, 36⟩,
  ⟨501, 33, 4, 4, 58⟩,
  ⟨501, 36, 4, 4, 56⟩,
  ⟨501, 37, 4, 4, 72⟩,
  ⟨501, 48, 4, 4, 58⟩,
  ⟨501, 52, 4, 4, 72⟩,
  ⟨501, 64, 4, 4, 36⟩,
  ⟨501, 65, 4, 4, 58⟩,
  ⟨501, 68, 4, 4, 56⟩,
  ⟨501, 69, 4, 4, 72⟩,
  ⟨501, 80, 4, 4, 58⟩,
  ⟨501, 84, 4, 4, 72⟩,
  ⟨501, 96, 4, 6, 58⟩,
  ⟨501, 97, 3, 7, 72⟩,
  ⟨501, 100, 3, 6, 72⟩,
  ⟨501, 101, 3, 7, 80⟩,
  ⟨501, 112, 3, 7, 72⟩,
  ⟨501, 116, 3, 7, 80⟩,
  ⟨501, 128, 4, 4, 36⟩,
  ⟨501, 129, 4, 4, 58⟩,
  ⟨501, 132, 4, 4, 56⟩,
  ⟨501, 133, 4, 4, 72⟩,
  ⟨501, 144, 4, 4, 58⟩,
  ⟨501, 148, 4, 4, 72⟩,
  ⟨501, 160, 4, 6, 58⟩,
  ⟨501, 161, 3, 7, 72⟩,
  ⟨501, 164, 3, 6, 72⟩,
  ⟨501, 165, 3, 7, 80⟩,
  ⟨501, 176, 3, 7, 72⟩,
  ⟨501, 180, 3, 7, 80⟩,
  ⟨501, 192, 4, 6, 58⟩,
  ⟨501, 193, 3, 7, 72⟩,
  ⟨501, 196, 3, 6, 72⟩,
  ⟨501, 197, 3, 7, 80⟩,
  ⟨501, 208, 3, 7, 72⟩,
  ⟨501, 212, 3, 7, 80⟩,
  ⟨501, 224, 2, 8, 68⟩,
  ⟨501, 225, 2, 8, 76⟩,
  ⟨501, 228, 2, 8, 76⟩,
  ⟨501, 229, 2, 10, 82⟩,
  ⟨501, 240, 2, 8, 76⟩,
  ⟨501, 244, 2, 10, 82⟩,
  ⟨501, 256, 4, 4, 36⟩,
  ⟨501, 257, 4, 4, 58⟩,
  ⟨501, 260, 4, 4, 56⟩,
  ⟨501, 261, 4, 4, 72⟩,
  ⟨501, 272, 4, 4, 58⟩,
  ⟨501, 276, 4, 4, 72⟩,
  ⟨501, 288, 4, 6, 58⟩,
  ⟨501, 289, 3, 7, 72⟩,
  ⟨501, 292, 3, 6, 72⟩,
  ⟨501, 293, 3, 7, 80⟩,
  ⟨501, 304, 3, 7, 72⟩,
  ⟨501, 308, 3, 7, 80⟩,
  ⟨501, 320, 4, 6, 58⟩,
  ⟨501, 321, 3, 7, 72⟩,
  ⟨501, 324, 3, 6, 72⟩,
  ⟨501, 325, 3, 7, 80⟩,
  ⟨501, 336, 3, 7, 72⟩,
  ⟨501, 340, 3, 7, 80⟩,
  ⟨501, 352, 2, 8, 68⟩,
  ⟨501, 353, 2, 8, 76⟩,
  ⟨501, 356, 2, 8, 76⟩,
  ⟨501, 357, 2, 10, 82⟩,
  ⟨501, 368, 2, 8, 76⟩,
  ⟨501, 372, 2, 10, 82⟩,
  ⟨501, 384, 4, 6, 58⟩,
  ⟨501, 385, 3, 7, 72⟩,
  ⟨501, 388, 3, 6, 72⟩,
  ⟨501, 389, 3, 7, 80⟩,
  ⟨501, 400, 3, 7, 72⟩,
  ⟨501, 404, 3, 7, 80⟩,
  ⟨501, 416, 2, 8, 68⟩,
  ⟨501, 417, 2, 8, 76⟩,
  ⟨501, 420, 2, 8, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange501J0Keys : erdos1011PriceS9A6L5EdgeRange501J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange501J0Domain 501 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange501J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange501J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange501J0 {R J : Nat}
    (hR : 501 ≤ R ∧ R < 502) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange501J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange501J0Keys erdos1011PriceS9A6L5EdgeRange501J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange501J0
