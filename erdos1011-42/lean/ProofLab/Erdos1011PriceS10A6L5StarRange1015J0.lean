import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1015J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A6L5StarRange1015J0Table : List Erdos1011PriceWitness := [
  ⟨1015, 1, 3, 3, 34⟩,
  ⟨1015, 2, 3, 3, 34⟩,
  ⟨1015, 4, 3, 1, 33⟩,
  ⟨1015, 5, 3, 3, 56⟩,
  ⟨1015, 16, 3, 1, 33⟩,
  ⟨1015, 18, 3, 3, 56⟩,
  ⟨1015, 20, 3, 3, 56⟩,
  ⟨1015, 32, 3, 3, 34⟩,
  ⟨1015, 33, 3, 5, 58⟩,
  ⟨1015, 34, 3, 5, 58⟩,
  ⟨1015, 36, 3, 3, 56⟩,
  ⟨1015, 37, 3, 5, 76⟩,
  ⟨1015, 48, 3, 3, 56⟩,
  ⟨1015, 50, 3, 5, 76⟩,
  ⟨1015, 52, 3, 5, 76⟩,
  ⟨1015, 64, 3, 3, 34⟩,
  ⟨1015, 65, 3, 5, 58⟩,
  ⟨1015, 66, 3, 5, 58⟩,
  ⟨1015, 68, 3, 3, 56⟩,
  ⟨1015, 69, 3, 5, 76⟩,
  ⟨1015, 80, 3, 3, 56⟩,
  ⟨1015, 82, 3, 5, 76⟩,
  ⟨1015, 84, 3, 5, 76⟩,
  ⟨1015, 96, 3, 5, 58⟩,
  ⟨1015, 97, 3, 7, 80⟩,
  ⟨1015, 98, 3, 7, 80⟩,
  ⟨1015, 100, 3, 5, 76⟩,
  ⟨1015, 101, 3, 7, 94⟩,
  ⟨1015, 112, 3, 5, 76⟩,
  ⟨1015, 114, 3, 7, 94⟩,
  ⟨1015, 116, 3, 6, 94⟩,
  ⟨1015, 128, 3, 3, 34⟩,
  ⟨1015, 129, 3, 5, 58⟩,
  ⟨1015, 130, 3, 5, 58⟩,
  ⟨1015, 132, 3, 3, 56⟩,
  ⟨1015, 133, 3, 5, 76⟩,
  ⟨1015, 144, 3, 3, 56⟩,
  ⟨1015, 146, 3, 5, 76⟩,
  ⟨1015, 148, 3, 5, 76⟩,
  ⟨1015, 160, 3, 5, 58⟩,
  ⟨1015, 161, 3, 7, 80⟩,
  ⟨1015, 162, 3, 7, 80⟩,
  ⟨1015, 164, 3, 5, 76⟩,
  ⟨1015, 165, 3, 7, 94⟩,
  ⟨1015, 176, 3, 5, 76⟩,
  ⟨1015, 178, 3, 7, 94⟩,
  ⟨1015, 180, 3, 6, 94⟩,
  ⟨1015, 192, 3, 5, 58⟩,
  ⟨1015, 193, 3, 7, 80⟩,
  ⟨1015, 194, 3, 7, 80⟩,
  ⟨1015, 196, 3, 5, 76⟩,
  ⟨1015, 197, 3, 7, 94⟩,
  ⟨1015, 208, 3, 5, 76⟩,
  ⟨1015, 210, 3, 7, 94⟩,
  ⟨1015, 212, 3, 6, 94⟩,
  ⟨1015, 224, 3, 7, 80⟩,
  ⟨1015, 225, 2, 8, 92⟩,
  ⟨1015, 226, 2, 8, 92⟩,
  ⟨1015, 228, 2, 8, 94⟩,
  ⟨1015, 229, 2, 10, 104⟩,
  ⟨1015, 240, 2, 8, 94⟩,
  ⟨1015, 242, 2, 10, 104⟩,
  ⟨1015, 244, 2, 8, 108⟩,
  ⟨1015, 256, 3, 3, 34⟩,
  ⟨1015, 257, 3, 5, 58⟩,
  ⟨1015, 258, 3, 5, 58⟩,
  ⟨1015, 260, 3, 3, 56⟩,
  ⟨1015, 261, 3, 5, 76⟩,
  ⟨1015, 272, 3, 3, 56⟩,
  ⟨1015, 274, 3, 5, 76⟩,
  ⟨1015, 276, 3, 5, 76⟩,
  ⟨1015, 288, 3, 5, 58⟩,
  ⟨1015, 289, 3, 7, 80⟩,
  ⟨1015, 290, 3, 7, 80⟩,
  ⟨1015, 292, 3, 5, 76⟩,
  ⟨1015, 293, 3, 7, 94⟩,
  ⟨1015, 304, 3, 5, 76⟩,
  ⟨1015, 306, 3, 7, 94⟩,
  ⟨1015, 308, 3, 6, 94⟩,
  ⟨1015, 320, 3, 5, 58⟩]

theorem erdos1011PriceS10A6L5StarRange1015J0Keys : erdos1011PriceS10A6L5StarRange1015J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1015J0Domain 1015 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1015J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1015J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1015J0 {R J : Nat}
    (hR : 1015 ≤ R ∧ R < 1016) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1015J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1015J0Keys erdos1011PriceS10A6L5StarRange1015J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1015J0
