import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1006J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 514))
def erdos1011PriceS10A7L5EdgeRange1006J0Table : List Erdos1011PriceWitness := [
  ⟨1006, 2, 4, 2, 32⟩,
  ⟨1006, 4, 4, 4, 32⟩,
  ⟨1006, 8, 4, 2, 32⟩,
  ⟨1006, 10, 3, 4, 56⟩,
  ⟨1006, 32, 4, 4, 32⟩,
  ⟨1006, 34, 3, 5, 58⟩,
  ⟨1006, 36, 3, 5, 58⟩,
  ⟨1006, 40, 3, 5, 58⟩,
  ⟨1006, 42, 3, 5, 73⟩,
  ⟨1006, 64, 4, 4, 32⟩,
  ⟨1006, 66, 3, 5, 58⟩,
  ⟨1006, 68, 3, 5, 58⟩,
  ⟨1006, 72, 3, 5, 58⟩,
  ⟨1006, 74, 3, 5, 73⟩,
  ⟨1006, 96, 3, 5, 58⟩,
  ⟨1006, 98, 3, 7, 76⟩,
  ⟨1006, 100, 3, 7, 76⟩,
  ⟨1006, 104, 3, 7, 76⟩,
  ⟨1006, 106, 3, 7, 87⟩,
  ⟨1006, 128, 4, 4, 32⟩,
  ⟨1006, 130, 3, 5, 58⟩,
  ⟨1006, 132, 3, 5, 58⟩,
  ⟨1006, 136, 3, 5, 58⟩,
  ⟨1006, 138, 3, 5, 73⟩,
  ⟨1006, 160, 3, 5, 58⟩,
  ⟨1006, 162, 3, 7, 76⟩,
  ⟨1006, 164, 3, 7, 76⟩,
  ⟨1006, 168, 3, 7, 76⟩,
  ⟨1006, 170, 3, 7, 87⟩,
  ⟨1006, 192, 3, 5, 58⟩,
  ⟨1006, 194, 3, 7, 76⟩,
  ⟨1006, 196, 3, 7, 76⟩,
  ⟨1006, 200, 3, 7, 76⟩,
  ⟨1006, 202, 3, 7, 87⟩,
  ⟨1006, 224, 3, 7, 76⟩,
  ⟨1006, 226, 3, 8, 91⟩,
  ⟨1006, 228, 3, 9, 92⟩,
  ⟨1006, 232, 3, 8, 91⟩,
  ⟨1006, 234, 3, 9, 99⟩,
  ⟨1006, 256, 4, 4, 32⟩,
  ⟨1006, 258, 3, 5, 58⟩,
  ⟨1006, 260, 3, 5, 58⟩,
  ⟨1006, 264, 3, 5, 58⟩,
  ⟨1006, 266, 3, 5, 73⟩,
  ⟨1006, 288, 3, 5, 58⟩,
  ⟨1006, 290, 3, 7, 76⟩,
  ⟨1006, 292, 3, 7, 76⟩,
  ⟨1006, 296, 3, 7, 76⟩,
  ⟨1006, 298, 3, 7, 87⟩,
  ⟨1006, 320, 3, 5, 58⟩,
  ⟨1006, 322, 3, 7, 76⟩,
  ⟨1006, 324, 3, 7, 76⟩,
  ⟨1006, 328, 3, 7, 76⟩,
  ⟨1006, 330, 3, 7, 87⟩,
  ⟨1006, 352, 3, 7, 76⟩,
  ⟨1006, 354, 3, 8, 91⟩,
  ⟨1006, 356, 3, 9, 92⟩,
  ⟨1006, 360, 3, 8, 91⟩,
  ⟨1006, 362, 3, 9, 99⟩,
  ⟨1006, 384, 3, 5, 58⟩,
  ⟨1006, 386, 3, 7, 76⟩,
  ⟨1006, 388, 3, 7, 76⟩,
  ⟨1006, 392, 3, 7, 76⟩,
  ⟨1006, 394, 3, 7, 87⟩,
  ⟨1006, 416, 3, 7, 76⟩,
  ⟨1006, 418, 3, 8, 91⟩,
  ⟨1006, 420, 3, 9, 92⟩,
  ⟨1006, 424, 3, 8, 91⟩,
  ⟨1006, 426, 3, 9, 99⟩,
  ⟨1006, 448, 3, 7, 76⟩,
  ⟨1006, 450, 3, 8, 91⟩,
  ⟨1006, 452, 3, 9, 92⟩,
  ⟨1006, 456, 3, 8, 91⟩,
  ⟨1006, 458, 3, 9, 99⟩,
  ⟨1006, 480, 2, 10, 92⟩,
  ⟨1006, 482, 2, 10, 100⟩,
  ⟨1006, 484, 2, 10, 100⟩,
  ⟨1006, 488, 2, 10, 100⟩,
  ⟨1006, 490, 2, 10, 108⟩,
  ⟨1006, 512, 4, 4, 32⟩]

theorem erdos1011PriceS10A7L5EdgeRange1006J0Keys : erdos1011PriceS10A7L5EdgeRange1006J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1006J0Domain 1006 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1006J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1006J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1006J0 {R J : Nat}
    (hR : 1006 ≤ R ∧ R < 1007) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 514)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1006J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1006J0Keys erdos1011PriceS10A7L5EdgeRange1006J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1006J0
