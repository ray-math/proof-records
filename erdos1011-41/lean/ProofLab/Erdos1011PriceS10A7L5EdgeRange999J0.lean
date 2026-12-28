import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange999J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 513))
def erdos1011PriceS10A7L5EdgeRange999J0Table : List Erdos1011PriceWitness := [
  ⟨999, 1, 4, 2, 32⟩,
  ⟨999, 2, 4, 4, 32⟩,
  ⟨999, 4, 4, 2, 32⟩,
  ⟨999, 5, 3, 4, 56⟩,
  ⟨999, 32, 4, 4, 32⟩,
  ⟨999, 33, 3, 5, 58⟩,
  ⟨999, 34, 3, 5, 58⟩,
  ⟨999, 36, 3, 5, 58⟩,
  ⟨999, 37, 3, 5, 73⟩,
  ⟨999, 64, 4, 4, 32⟩,
  ⟨999, 65, 3, 5, 58⟩,
  ⟨999, 66, 3, 5, 58⟩,
  ⟨999, 68, 3, 5, 58⟩,
  ⟨999, 69, 3, 5, 73⟩,
  ⟨999, 96, 3, 5, 58⟩,
  ⟨999, 97, 3, 7, 76⟩,
  ⟨999, 98, 3, 7, 76⟩,
  ⟨999, 100, 3, 7, 76⟩,
  ⟨999, 101, 3, 7, 87⟩,
  ⟨999, 128, 4, 4, 32⟩,
  ⟨999, 129, 3, 5, 58⟩,
  ⟨999, 130, 3, 5, 58⟩,
  ⟨999, 132, 3, 5, 58⟩,
  ⟨999, 133, 3, 5, 73⟩,
  ⟨999, 160, 3, 5, 58⟩,
  ⟨999, 161, 3, 7, 76⟩,
  ⟨999, 162, 3, 7, 76⟩,
  ⟨999, 164, 3, 7, 76⟩,
  ⟨999, 165, 3, 7, 87⟩,
  ⟨999, 192, 3, 5, 58⟩,
  ⟨999, 193, 3, 7, 76⟩,
  ⟨999, 194, 3, 7, 76⟩,
  ⟨999, 196, 3, 7, 76⟩,
  ⟨999, 197, 3, 7, 87⟩,
  ⟨999, 224, 3, 7, 76⟩,
  ⟨999, 225, 3, 8, 91⟩,
  ⟨999, 226, 3, 9, 92⟩,
  ⟨999, 228, 3, 8, 91⟩,
  ⟨999, 229, 3, 9, 99⟩,
  ⟨999, 256, 4, 4, 32⟩,
  ⟨999, 257, 3, 5, 58⟩,
  ⟨999, 258, 3, 5, 58⟩,
  ⟨999, 260, 3, 5, 58⟩,
  ⟨999, 261, 3, 5, 73⟩,
  ⟨999, 288, 3, 5, 58⟩,
  ⟨999, 289, 3, 7, 76⟩,
  ⟨999, 290, 3, 7, 76⟩,
  ⟨999, 292, 3, 7, 76⟩,
  ⟨999, 293, 3, 7, 87⟩,
  ⟨999, 320, 3, 5, 58⟩,
  ⟨999, 321, 3, 7, 76⟩,
  ⟨999, 322, 3, 7, 76⟩,
  ⟨999, 324, 3, 7, 76⟩,
  ⟨999, 325, 3, 7, 87⟩,
  ⟨999, 352, 3, 7, 76⟩,
  ⟨999, 353, 3, 8, 91⟩,
  ⟨999, 354, 3, 9, 92⟩,
  ⟨999, 356, 3, 8, 91⟩,
  ⟨999, 357, 3, 9, 99⟩,
  ⟨999, 384, 3, 5, 58⟩,
  ⟨999, 385, 3, 7, 76⟩,
  ⟨999, 386, 3, 7, 76⟩,
  ⟨999, 388, 3, 7, 76⟩,
  ⟨999, 389, 3, 7, 87⟩,
  ⟨999, 416, 3, 7, 76⟩,
  ⟨999, 417, 3, 8, 91⟩,
  ⟨999, 418, 3, 9, 92⟩,
  ⟨999, 420, 3, 8, 91⟩,
  ⟨999, 421, 3, 9, 99⟩,
  ⟨999, 448, 3, 7, 76⟩,
  ⟨999, 449, 3, 8, 91⟩,
  ⟨999, 450, 3, 9, 92⟩,
  ⟨999, 452, 3, 8, 91⟩,
  ⟨999, 453, 3, 9, 99⟩,
  ⟨999, 480, 2, 10, 92⟩,
  ⟨999, 481, 2, 10, 100⟩,
  ⟨999, 482, 2, 10, 100⟩,
  ⟨999, 484, 2, 10, 100⟩,
  ⟨999, 485, 2, 10, 108⟩,
  ⟨999, 512, 4, 4, 32⟩]

theorem erdos1011PriceS10A7L5EdgeRange999J0Keys : erdos1011PriceS10A7L5EdgeRange999J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange999J0Domain 999 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange999J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange999J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange999J0 {R J : Nat}
    (hR : 999 ≤ R ∧ R < 1000) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 513)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange999J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange999J0Keys erdos1011PriceS10A7L5EdgeRange999J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange999J0
