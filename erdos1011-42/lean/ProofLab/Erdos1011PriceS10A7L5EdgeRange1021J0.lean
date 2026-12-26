import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange1021J0Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A7L5EdgeRange1021J0Table : List Erdos1011PriceWitness := [
  ⟨1021, 1, 3, 1, 33⟩,
  ⟨1021, 4, 3, 1, 33⟩,
  ⟨1021, 5, 3, 3, 56⟩,
  ⟨1021, 8, 3, 3, 34⟩,
  ⟨1021, 9, 3, 3, 56⟩,
  ⟨1021, 16, 3, 3, 34⟩,
  ⟨1021, 20, 3, 3, 56⟩,
  ⟨1021, 32, 3, 3, 34⟩,
  ⟨1021, 33, 3, 3, 56⟩,
  ⟨1021, 36, 3, 3, 56⟩,
  ⟨1021, 37, 3, 5, 76⟩,
  ⟨1021, 40, 3, 5, 58⟩,
  ⟨1021, 41, 3, 5, 76⟩,
  ⟨1021, 48, 3, 5, 58⟩,
  ⟨1021, 52, 3, 5, 76⟩,
  ⟨1021, 64, 3, 3, 34⟩,
  ⟨1021, 65, 3, 3, 56⟩,
  ⟨1021, 68, 3, 3, 56⟩,
  ⟨1021, 69, 3, 5, 76⟩,
  ⟨1021, 72, 3, 5, 58⟩,
  ⟨1021, 73, 3, 5, 76⟩,
  ⟨1021, 80, 3, 5, 58⟩,
  ⟨1021, 84, 3, 5, 76⟩,
  ⟨1021, 96, 3, 5, 58⟩,
  ⟨1021, 97, 3, 5, 76⟩,
  ⟨1021, 100, 3, 5, 76⟩,
  ⟨1021, 101, 3, 6, 94⟩,
  ⟨1021, 104, 3, 7, 80⟩,
  ⟨1021, 105, 3, 7, 94⟩,
  ⟨1021, 112, 3, 7, 80⟩,
  ⟨1021, 116, 3, 7, 94⟩,
  ⟨1021, 128, 3, 3, 34⟩,
  ⟨1021, 129, 3, 3, 56⟩,
  ⟨1021, 132, 3, 3, 56⟩,
  ⟨1021, 133, 3, 5, 76⟩,
  ⟨1021, 136, 3, 5, 58⟩,
  ⟨1021, 137, 3, 5, 76⟩,
  ⟨1021, 144, 3, 5, 58⟩,
  ⟨1021, 148, 3, 5, 76⟩,
  ⟨1021, 160, 3, 5, 58⟩,
  ⟨1021, 161, 3, 5, 76⟩,
  ⟨1021, 164, 3, 5, 76⟩,
  ⟨1021, 165, 3, 6, 94⟩,
  ⟨1021, 168, 3, 7, 80⟩,
  ⟨1021, 169, 3, 7, 94⟩,
  ⟨1021, 176, 3, 7, 80⟩,
  ⟨1021, 180, 3, 7, 94⟩,
  ⟨1021, 192, 3, 5, 58⟩,
  ⟨1021, 193, 3, 5, 76⟩,
  ⟨1021, 196, 3, 5, 76⟩,
  ⟨1021, 197, 3, 6, 94⟩,
  ⟨1021, 200, 3, 7, 80⟩,
  ⟨1021, 201, 3, 7, 94⟩,
  ⟨1021, 208, 3, 7, 80⟩,
  ⟨1021, 212, 3, 7, 94⟩,
  ⟨1021, 224, 3, 7, 80⟩,
  ⟨1021, 225, 2, 8, 94⟩,
  ⟨1021, 228, 2, 8, 94⟩,
  ⟨1021, 229, 3, 8, 108⟩,
  ⟨1021, 232, 2, 8, 94⟩,
  ⟨1021, 233, 2, 10, 104⟩,
  ⟨1021, 240, 2, 8, 94⟩,
  ⟨1021, 244, 2, 10, 104⟩,
  ⟨1021, 256, 3, 3, 34⟩,
  ⟨1021, 257, 3, 3, 56⟩,
  ⟨1021, 260, 3, 3, 56⟩,
  ⟨1021, 261, 3, 5, 76⟩,
  ⟨1021, 264, 3, 5, 58⟩,
  ⟨1021, 265, 3, 5, 76⟩,
  ⟨1021, 272, 3, 5, 58⟩,
  ⟨1021, 276, 3, 5, 76⟩,
  ⟨1021, 288, 3, 5, 58⟩,
  ⟨1021, 289, 3, 5, 76⟩,
  ⟨1021, 292, 3, 5, 76⟩,
  ⟨1021, 293, 3, 6, 94⟩,
  ⟨1021, 296, 3, 7, 80⟩,
  ⟨1021, 297, 3, 7, 94⟩,
  ⟨1021, 304, 3, 7, 80⟩,
  ⟨1021, 308, 3, 7, 94⟩,
  ⟨1021, 320, 3, 5, 58⟩]

theorem erdos1011PriceS10A7L5EdgeRange1021J0Keys : erdos1011PriceS10A7L5EdgeRange1021J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange1021J0Domain 1021 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange1021J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange1021J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange1021J0 {R J : Nat}
    (hR : 1021 ≤ R ∧ R < 1022) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange1021J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange1021J0Keys erdos1011PriceS10A7L5EdgeRange1021J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange1021J0
