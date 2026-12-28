import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange502J0Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (0 ≤ J ∧ J < 432))
def erdos1011PriceS9A6L5EdgeRange502J0Table : List Erdos1011PriceWitness := [
  ⟨502, 2, 4, 2, 36⟩,
  ⟨502, 4, 4, 2, 36⟩,
  ⟨502, 16, 4, 0, 34⟩,
  ⟨502, 18, 4, 2, 56⟩,
  ⟨502, 20, 4, 2, 56⟩,
  ⟨502, 32, 4, 4, 36⟩,
  ⟨502, 34, 4, 4, 58⟩,
  ⟨502, 36, 4, 4, 58⟩,
  ⟨502, 48, 4, 4, 56⟩,
  ⟨502, 50, 4, 4, 72⟩,
  ⟨502, 52, 4, 4, 72⟩,
  ⟨502, 64, 4, 4, 36⟩,
  ⟨502, 66, 4, 4, 58⟩,
  ⟨502, 68, 4, 4, 58⟩,
  ⟨502, 80, 4, 4, 56⟩,
  ⟨502, 82, 4, 4, 72⟩,
  ⟨502, 84, 4, 4, 72⟩,
  ⟨502, 96, 4, 6, 58⟩,
  ⟨502, 98, 3, 7, 72⟩,
  ⟨502, 100, 3, 7, 72⟩,
  ⟨502, 112, 3, 6, 72⟩,
  ⟨502, 114, 3, 7, 80⟩,
  ⟨502, 116, 3, 7, 80⟩,
  ⟨502, 128, 4, 4, 36⟩,
  ⟨502, 130, 4, 4, 58⟩,
  ⟨502, 132, 4, 4, 58⟩,
  ⟨502, 144, 4, 4, 56⟩,
  ⟨502, 146, 4, 4, 72⟩,
  ⟨502, 148, 4, 4, 72⟩,
  ⟨502, 160, 4, 6, 58⟩,
  ⟨502, 162, 3, 7, 72⟩,
  ⟨502, 164, 3, 7, 72⟩,
  ⟨502, 176, 3, 6, 72⟩,
  ⟨502, 178, 3, 7, 80⟩,
  ⟨502, 180, 3, 7, 80⟩,
  ⟨502, 192, 4, 6, 58⟩,
  ⟨502, 194, 3, 7, 72⟩,
  ⟨502, 196, 3, 7, 72⟩,
  ⟨502, 208, 3, 6, 72⟩,
  ⟨502, 210, 3, 7, 80⟩,
  ⟨502, 212, 3, 7, 80⟩,
  ⟨502, 224, 2, 8, 68⟩,
  ⟨502, 226, 2, 8, 76⟩,
  ⟨502, 228, 2, 8, 76⟩,
  ⟨502, 240, 2, 8, 76⟩,
  ⟨502, 242, 2, 10, 82⟩,
  ⟨502, 244, 2, 10, 82⟩,
  ⟨502, 256, 4, 4, 36⟩,
  ⟨502, 258, 4, 4, 58⟩,
  ⟨502, 260, 4, 4, 58⟩,
  ⟨502, 272, 4, 4, 56⟩,
  ⟨502, 274, 4, 4, 72⟩,
  ⟨502, 276, 4, 4, 72⟩,
  ⟨502, 288, 4, 6, 58⟩,
  ⟨502, 290, 3, 7, 72⟩,
  ⟨502, 292, 3, 7, 72⟩,
  ⟨502, 304, 3, 6, 72⟩,
  ⟨502, 306, 3, 7, 80⟩,
  ⟨502, 308, 3, 7, 80⟩,
  ⟨502, 320, 4, 6, 58⟩,
  ⟨502, 322, 3, 7, 72⟩,
  ⟨502, 324, 3, 7, 72⟩,
  ⟨502, 336, 3, 6, 72⟩,
  ⟨502, 338, 3, 7, 80⟩,
  ⟨502, 340, 3, 7, 80⟩,
  ⟨502, 352, 2, 8, 68⟩,
  ⟨502, 354, 2, 8, 76⟩,
  ⟨502, 356, 2, 8, 76⟩,
  ⟨502, 368, 2, 8, 76⟩,
  ⟨502, 370, 2, 10, 82⟩,
  ⟨502, 372, 2, 10, 82⟩,
  ⟨502, 384, 4, 6, 58⟩,
  ⟨502, 386, 3, 7, 72⟩,
  ⟨502, 388, 3, 7, 72⟩,
  ⟨502, 400, 3, 6, 72⟩,
  ⟨502, 402, 3, 7, 80⟩,
  ⟨502, 404, 3, 7, 80⟩,
  ⟨502, 416, 2, 8, 68⟩,
  ⟨502, 418, 2, 8, 76⟩,
  ⟨502, 420, 2, 8, 76⟩]

theorem erdos1011PriceS9A6L5EdgeRange502J0Keys : erdos1011PriceS9A6L5EdgeRange502J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange502J0Domain 502 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange502J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange502J0Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange502J0 {R J : Nat}
    (hR : 502 ≤ R ∧ R < 503) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 0 ≤ J ∧ J < 432)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange502J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange502J0Keys erdos1011PriceS9A6L5EdgeRange502J0Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange502J0
