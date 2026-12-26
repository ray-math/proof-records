import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1017J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 513))
def erdos1011PriceS10A7L5EdgeRange1017J0Table : List Erdos1011PriceWitness := [
  ⟨1017, 1, 4, 2, 32⟩,
  ⟨1017, 8, 4, 2, 32⟩,
  ⟨1017, 9, 3, 4, 56⟩,
  ⟨1017, 16, 4, 4, 32⟩,
  ⟨1017, 32, 4, 4, 32⟩,
  ⟨1017, 33, 3, 5, 58⟩,
  ⟨1017, 40, 3, 5, 58⟩,
  ⟨1017, 41, 3, 5, 73⟩,
  ⟨1017, 48, 3, 5, 58⟩,
  ⟨1017, 64, 4, 4, 32⟩,
  ⟨1017, 65, 3, 5, 58⟩,
  ⟨1017, 72, 3, 5, 58⟩,
  ⟨1017, 73, 3, 5, 73⟩,
  ⟨1017, 80, 3, 5, 58⟩,
  ⟨1017, 96, 3, 5, 58⟩,
  ⟨1017, 97, 3, 7, 76⟩,
  ⟨1017, 104, 3, 7, 76⟩,
  ⟨1017, 105, 3, 7, 87⟩,
  ⟨1017, 112, 3, 7, 76⟩,
  ⟨1017, 128, 4, 4, 32⟩,
  ⟨1017, 129, 3, 5, 58⟩,
  ⟨1017, 136, 3, 5, 58⟩,
  ⟨1017, 137, 3, 5, 73⟩,
  ⟨1017, 144, 3, 5, 58⟩,
  ⟨1017, 160, 3, 5, 58⟩,
  ⟨1017, 161, 3, 7, 76⟩,
  ⟨1017, 168, 3, 7, 76⟩,
  ⟨1017, 169, 3, 7, 87⟩,
  ⟨1017, 176, 3, 7, 76⟩,
  ⟨1017, 192, 3, 5, 58⟩,
  ⟨1017, 193, 3, 7, 76⟩,
  ⟨1017, 200, 3, 7, 76⟩,
  ⟨1017, 201, 3, 7, 87⟩,
  ⟨1017, 208, 3, 7, 76⟩,
  ⟨1017, 224, 3, 7, 76⟩,
  ⟨1017, 225, 3, 8, 91⟩,
  ⟨1017, 232, 3, 8, 91⟩,
  ⟨1017, 233, 3, 9, 99⟩,
  ⟨1017, 240, 3, 9, 92⟩,
  ⟨1017, 256, 4, 4, 32⟩,
  ⟨1017, 257, 3, 5, 58⟩,
  ⟨1017, 264, 3, 5, 58⟩,
  ⟨1017, 265, 3, 5, 73⟩,
  ⟨1017, 272, 3, 5, 58⟩,
  ⟨1017, 288, 3, 5, 58⟩,
  ⟨1017, 289, 3, 7, 76⟩,
  ⟨1017, 296, 3, 7, 76⟩,
  ⟨1017, 297, 3, 7, 87⟩,
  ⟨1017, 304, 3, 7, 76⟩,
  ⟨1017, 320, 3, 5, 58⟩,
  ⟨1017, 321, 3, 7, 76⟩,
  ⟨1017, 328, 3, 7, 76⟩,
  ⟨1017, 329, 3, 7, 87⟩,
  ⟨1017, 336, 3, 7, 76⟩,
  ⟨1017, 352, 3, 7, 76⟩,
  ⟨1017, 353, 3, 8, 91⟩,
  ⟨1017, 360, 3, 8, 91⟩,
  ⟨1017, 361, 3, 9, 99⟩,
  ⟨1017, 368, 3, 9, 92⟩,
  ⟨1017, 384, 3, 5, 58⟩,
  ⟨1017, 385, 3, 7, 76⟩,
  ⟨1017, 392, 3, 7, 76⟩,
  ⟨1017, 393, 3, 7, 87⟩,
  ⟨1017, 400, 3, 7, 76⟩,
  ⟨1017, 416, 3, 7, 76⟩,
  ⟨1017, 417, 3, 8, 91⟩,
  ⟨1017, 424, 3, 8, 91⟩,
  ⟨1017, 425, 3, 9, 99⟩,
  ⟨1017, 432, 3, 9, 92⟩,
  ⟨1017, 448, 3, 7, 76⟩,
  ⟨1017, 449, 3, 8, 91⟩,
  ⟨1017, 456, 3, 8, 91⟩,
  ⟨1017, 457, 3, 9, 99⟩,
  ⟨1017, 464, 3, 9, 92⟩,
  ⟨1017, 480, 2, 10, 92⟩,
  ⟨1017, 481, 2, 10, 100⟩,
  ⟨1017, 488, 2, 10, 100⟩,
  ⟨1017, 489, 2, 10, 108⟩,
  ⟨1017, 496, 2, 10, 100⟩,
  ⟨1017, 512, 4, 4, 32⟩]

theorem erdos1011PriceS10A7L5EdgeRange1017J0Keys : erdos1011PriceS10A7L5EdgeRange1017J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1017J0Domain 1017 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1017J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1017J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1017J0 {R J : Nat}
    (hR : 1017 ≤ R ∧ R < 1018) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 513)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1017J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1017J0Keys erdos1011PriceS10A7L5EdgeRange1017J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1017J0
