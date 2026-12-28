import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1022J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 322))
def erdos1011PriceS10A7L5EdgeRange1022J0Table : List Erdos1011PriceWitness := [
  ⟨1022, 2, 3, 1, 33⟩,
  ⟨1022, 4, 3, 3, 34⟩,
  ⟨1022, 8, 3, 3, 34⟩,
  ⟨1022, 10, 3, 3, 56⟩,
  ⟨1022, 16, 3, 1, 33⟩,
  ⟨1022, 18, 3, 3, 56⟩,
  ⟨1022, 20, 3, 3, 56⟩,
  ⟨1022, 32, 3, 3, 34⟩,
  ⟨1022, 34, 3, 3, 56⟩,
  ⟨1022, 36, 3, 5, 58⟩,
  ⟨1022, 40, 3, 5, 58⟩,
  ⟨1022, 42, 3, 5, 76⟩,
  ⟨1022, 48, 3, 3, 56⟩,
  ⟨1022, 50, 3, 5, 76⟩,
  ⟨1022, 52, 3, 5, 76⟩,
  ⟨1022, 64, 3, 3, 34⟩,
  ⟨1022, 66, 3, 3, 56⟩,
  ⟨1022, 68, 3, 5, 58⟩,
  ⟨1022, 72, 3, 5, 58⟩,
  ⟨1022, 74, 3, 5, 76⟩,
  ⟨1022, 80, 3, 3, 56⟩,
  ⟨1022, 82, 3, 5, 76⟩,
  ⟨1022, 84, 3, 5, 76⟩,
  ⟨1022, 96, 3, 5, 58⟩,
  ⟨1022, 98, 3, 5, 76⟩,
  ⟨1022, 100, 3, 7, 80⟩,
  ⟨1022, 104, 3, 7, 80⟩,
  ⟨1022, 106, 3, 7, 94⟩,
  ⟨1022, 112, 3, 5, 76⟩,
  ⟨1022, 114, 3, 6, 94⟩,
  ⟨1022, 116, 3, 7, 94⟩,
  ⟨1022, 128, 3, 3, 34⟩,
  ⟨1022, 130, 3, 3, 56⟩,
  ⟨1022, 132, 3, 5, 58⟩,
  ⟨1022, 136, 3, 5, 58⟩,
  ⟨1022, 138, 3, 5, 76⟩,
  ⟨1022, 144, 3, 3, 56⟩,
  ⟨1022, 146, 3, 5, 76⟩,
  ⟨1022, 148, 3, 5, 76⟩,
  ⟨1022, 160, 3, 5, 58⟩,
  ⟨1022, 162, 3, 5, 76⟩,
  ⟨1022, 164, 3, 7, 80⟩,
  ⟨1022, 168, 3, 7, 80⟩,
  ⟨1022, 170, 3, 7, 94⟩,
  ⟨1022, 176, 3, 5, 76⟩,
  ⟨1022, 178, 3, 6, 94⟩,
  ⟨1022, 180, 3, 7, 94⟩,
  ⟨1022, 192, 3, 5, 58⟩,
  ⟨1022, 194, 3, 5, 76⟩,
  ⟨1022, 196, 3, 7, 80⟩,
  ⟨1022, 200, 3, 7, 80⟩,
  ⟨1022, 202, 3, 7, 94⟩,
  ⟨1022, 208, 3, 5, 76⟩,
  ⟨1022, 210, 3, 6, 94⟩,
  ⟨1022, 212, 3, 7, 94⟩,
  ⟨1022, 224, 3, 7, 80⟩,
  ⟨1022, 226, 2, 8, 94⟩,
  ⟨1022, 228, 2, 8, 94⟩,
  ⟨1022, 232, 2, 8, 94⟩,
  ⟨1022, 234, 2, 10, 104⟩,
  ⟨1022, 240, 2, 8, 94⟩,
  ⟨1022, 242, 3, 8, 108⟩,
  ⟨1022, 244, 2, 10, 104⟩,
  ⟨1022, 256, 3, 3, 34⟩,
  ⟨1022, 258, 3, 3, 56⟩,
  ⟨1022, 260, 3, 5, 58⟩,
  ⟨1022, 264, 3, 5, 58⟩,
  ⟨1022, 266, 3, 5, 76⟩,
  ⟨1022, 272, 3, 3, 56⟩,
  ⟨1022, 274, 3, 5, 76⟩,
  ⟨1022, 276, 3, 5, 76⟩,
  ⟨1022, 288, 3, 5, 58⟩,
  ⟨1022, 290, 3, 5, 76⟩,
  ⟨1022, 292, 3, 7, 80⟩,
  ⟨1022, 296, 3, 7, 80⟩,
  ⟨1022, 298, 3, 7, 94⟩,
  ⟨1022, 304, 3, 5, 76⟩,
  ⟨1022, 306, 3, 6, 94⟩,
  ⟨1022, 308, 3, 7, 94⟩,
  ⟨1022, 320, 3, 5, 58⟩]

theorem erdos1011PriceS10A7L5EdgeRange1022J0Keys : erdos1011PriceS10A7L5EdgeRange1022J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1022J0Domain 1022 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1022J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1022J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1022J0 {R J : Nat}
    (hR : 1022 ≤ R ∧ R < 1023) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 322)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1022J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1022J0Keys erdos1011PriceS10A7L5EdgeRange1022J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1022J0
