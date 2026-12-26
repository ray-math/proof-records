import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1007J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A6L5StarRange1007J0Table : List Erdos1011PriceWitness := [
  ⟨1007, 1, 3, 1, 33⟩,
  ⟨1007, 2, 3, 3, 34⟩,
  ⟨1007, 4, 3, 3, 34⟩,
  ⟨1007, 5, 3, 3, 56⟩,
  ⟨1007, 8, 3, 1, 33⟩,
  ⟨1007, 9, 3, 3, 56⟩,
  ⟨1007, 10, 3, 3, 56⟩,
  ⟨1007, 32, 3, 3, 34⟩,
  ⟨1007, 33, 3, 3, 56⟩,
  ⟨1007, 34, 3, 5, 58⟩,
  ⟨1007, 36, 3, 5, 58⟩,
  ⟨1007, 37, 3, 5, 76⟩,
  ⟨1007, 40, 3, 3, 56⟩,
  ⟨1007, 41, 3, 5, 76⟩,
  ⟨1007, 42, 3, 5, 76⟩,
  ⟨1007, 64, 3, 3, 34⟩,
  ⟨1007, 65, 3, 3, 56⟩,
  ⟨1007, 66, 3, 5, 58⟩,
  ⟨1007, 68, 3, 5, 58⟩,
  ⟨1007, 69, 3, 5, 76⟩,
  ⟨1007, 72, 3, 3, 56⟩,
  ⟨1007, 73, 3, 5, 76⟩,
  ⟨1007, 74, 3, 5, 76⟩,
  ⟨1007, 96, 3, 5, 58⟩,
  ⟨1007, 97, 3, 5, 76⟩,
  ⟨1007, 98, 3, 7, 80⟩,
  ⟨1007, 100, 3, 7, 80⟩,
  ⟨1007, 101, 3, 7, 94⟩,
  ⟨1007, 104, 3, 5, 76⟩,
  ⟨1007, 105, 3, 6, 94⟩,
  ⟨1007, 106, 3, 7, 94⟩,
  ⟨1007, 128, 3, 3, 34⟩,
  ⟨1007, 129, 3, 3, 56⟩,
  ⟨1007, 130, 3, 5, 58⟩,
  ⟨1007, 132, 3, 5, 58⟩,
  ⟨1007, 133, 3, 5, 76⟩,
  ⟨1007, 136, 3, 3, 56⟩,
  ⟨1007, 137, 3, 5, 76⟩,
  ⟨1007, 138, 3, 5, 76⟩,
  ⟨1007, 160, 3, 5, 58⟩,
  ⟨1007, 161, 3, 5, 76⟩,
  ⟨1007, 162, 3, 7, 80⟩,
  ⟨1007, 164, 3, 7, 80⟩,
  ⟨1007, 165, 3, 7, 94⟩,
  ⟨1007, 168, 3, 5, 76⟩,
  ⟨1007, 169, 3, 6, 94⟩,
  ⟨1007, 170, 3, 7, 94⟩,
  ⟨1007, 192, 3, 5, 58⟩,
  ⟨1007, 193, 3, 5, 76⟩,
  ⟨1007, 194, 3, 7, 80⟩,
  ⟨1007, 196, 3, 7, 80⟩,
  ⟨1007, 197, 3, 7, 94⟩,
  ⟨1007, 200, 3, 5, 76⟩,
  ⟨1007, 201, 3, 6, 94⟩,
  ⟨1007, 202, 3, 7, 94⟩,
  ⟨1007, 224, 3, 7, 80⟩,
  ⟨1007, 225, 2, 8, 94⟩,
  ⟨1007, 226, 2, 8, 92⟩,
  ⟨1007, 228, 2, 8, 92⟩,
  ⟨1007, 229, 2, 10, 104⟩,
  ⟨1007, 232, 2, 8, 94⟩,
  ⟨1007, 233, 2, 8, 108⟩,
  ⟨1007, 234, 2, 10, 104⟩,
  ⟨1007, 256, 3, 3, 34⟩,
  ⟨1007, 257, 3, 3, 56⟩,
  ⟨1007, 258, 3, 5, 58⟩,
  ⟨1007, 260, 3, 5, 58⟩,
  ⟨1007, 261, 3, 5, 76⟩,
  ⟨1007, 264, 3, 3, 56⟩,
  ⟨1007, 265, 3, 5, 76⟩,
  ⟨1007, 266, 3, 5, 76⟩,
  ⟨1007, 288, 3, 5, 58⟩,
  ⟨1007, 289, 3, 5, 76⟩,
  ⟨1007, 290, 3, 7, 80⟩,
  ⟨1007, 292, 3, 7, 80⟩,
  ⟨1007, 293, 3, 7, 94⟩,
  ⟨1007, 296, 3, 5, 76⟩,
  ⟨1007, 297, 3, 6, 94⟩,
  ⟨1007, 298, 3, 7, 94⟩,
  ⟨1007, 320, 3, 5, 58⟩]

theorem erdos1011PriceS10A6L5StarRange1007J0Keys : erdos1011PriceS10A6L5StarRange1007J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1007J0Domain 1007 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1007J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1007J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1007J0 {R J : Nat}
    (hR : 1007 ≤ R ∧ R < 1008) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1007J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1007J0Keys erdos1011PriceS10A6L5StarRange1007J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1007J0
