import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1019J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A7L5EdgeRange1019J0Table : List Erdos1011PriceWitness := [
  ⟨1019, 1, 3, 3, 34⟩,
  ⟨1019, 2, 3, 1, 33⟩,
  ⟨1019, 8, 3, 1, 33⟩,
  ⟨1019, 9, 3, 3, 56⟩,
  ⟨1019, 10, 3, 3, 56⟩,
  ⟨1019, 16, 3, 3, 34⟩,
  ⟨1019, 18, 3, 3, 56⟩,
  ⟨1019, 32, 3, 3, 34⟩,
  ⟨1019, 33, 3, 5, 58⟩,
  ⟨1019, 34, 3, 3, 56⟩,
  ⟨1019, 40, 3, 3, 56⟩,
  ⟨1019, 41, 3, 5, 76⟩,
  ⟨1019, 42, 3, 5, 76⟩,
  ⟨1019, 48, 3, 5, 58⟩,
  ⟨1019, 50, 3, 5, 76⟩,
  ⟨1019, 64, 3, 3, 34⟩,
  ⟨1019, 65, 3, 5, 58⟩,
  ⟨1019, 66, 3, 3, 56⟩,
  ⟨1019, 72, 3, 3, 56⟩,
  ⟨1019, 73, 3, 5, 76⟩,
  ⟨1019, 74, 3, 5, 76⟩,
  ⟨1019, 80, 3, 5, 58⟩,
  ⟨1019, 82, 3, 5, 76⟩,
  ⟨1019, 96, 3, 5, 58⟩,
  ⟨1019, 97, 3, 7, 80⟩,
  ⟨1019, 98, 3, 5, 76⟩,
  ⟨1019, 104, 3, 5, 76⟩,
  ⟨1019, 105, 3, 7, 94⟩,
  ⟨1019, 106, 3, 6, 94⟩,
  ⟨1019, 112, 3, 7, 80⟩,
  ⟨1019, 114, 3, 7, 94⟩,
  ⟨1019, 128, 3, 3, 34⟩,
  ⟨1019, 129, 3, 5, 58⟩,
  ⟨1019, 130, 3, 3, 56⟩,
  ⟨1019, 136, 3, 3, 56⟩,
  ⟨1019, 137, 3, 5, 76⟩,
  ⟨1019, 138, 3, 5, 76⟩,
  ⟨1019, 144, 3, 5, 58⟩,
  ⟨1019, 146, 3, 5, 76⟩,
  ⟨1019, 160, 3, 5, 58⟩,
  ⟨1019, 161, 3, 7, 80⟩,
  ⟨1019, 162, 3, 5, 76⟩,
  ⟨1019, 168, 3, 5, 76⟩,
  ⟨1019, 169, 3, 7, 94⟩,
  ⟨1019, 170, 3, 6, 94⟩,
  ⟨1019, 176, 3, 7, 80⟩,
  ⟨1019, 178, 3, 7, 94⟩,
  ⟨1019, 192, 3, 5, 58⟩,
  ⟨1019, 193, 3, 7, 80⟩,
  ⟨1019, 194, 3, 5, 76⟩,
  ⟨1019, 200, 3, 5, 76⟩,
  ⟨1019, 201, 3, 7, 94⟩,
  ⟨1019, 202, 3, 6, 94⟩,
  ⟨1019, 208, 3, 7, 80⟩,
  ⟨1019, 210, 3, 7, 94⟩,
  ⟨1019, 224, 3, 7, 80⟩,
  ⟨1019, 225, 2, 8, 94⟩,
  ⟨1019, 226, 2, 8, 94⟩,
  ⟨1019, 232, 2, 8, 94⟩,
  ⟨1019, 233, 2, 10, 104⟩,
  ⟨1019, 234, 3, 8, 108⟩,
  ⟨1019, 240, 2, 8, 94⟩,
  ⟨1019, 242, 2, 10, 104⟩,
  ⟨1019, 256, 3, 3, 34⟩,
  ⟨1019, 257, 3, 5, 58⟩,
  ⟨1019, 258, 3, 3, 56⟩,
  ⟨1019, 264, 3, 3, 56⟩,
  ⟨1019, 265, 3, 5, 76⟩,
  ⟨1019, 266, 3, 5, 76⟩,
  ⟨1019, 272, 3, 5, 58⟩,
  ⟨1019, 274, 3, 5, 76⟩,
  ⟨1019, 288, 3, 5, 58⟩,
  ⟨1019, 289, 3, 7, 80⟩,
  ⟨1019, 290, 3, 5, 76⟩,
  ⟨1019, 296, 3, 5, 76⟩,
  ⟨1019, 297, 3, 7, 94⟩,
  ⟨1019, 298, 3, 6, 94⟩,
  ⟨1019, 304, 3, 7, 80⟩,
  ⟨1019, 306, 3, 7, 94⟩,
  ⟨1019, 320, 3, 5, 58⟩]

theorem erdos1011PriceS10A7L5EdgeRange1019J0Keys : erdos1011PriceS10A7L5EdgeRange1019J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1019J0Domain 1019 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1019J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1019J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1019J0 {R J : Nat}
    (hR : 1019 ≤ R ∧ R < 1020) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1019J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1019J0Keys erdos1011PriceS10A7L5EdgeRange1019J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1019J0
