import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange503J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 321))
def erdos1011PriceS10A6L5StarRange503J0Table : List Erdos1011PriceWitness := [
  ⟨503, 1, 4, 4, 44⟩,
  ⟨503, 2, 4, 4, 44⟩,
  ⟨503, 4, 4, 2, 44⟩,
  ⟨503, 5, 4, 4, 70⟩,
  ⟨503, 16, 4, 2, 44⟩,
  ⟨503, 18, 4, 4, 70⟩,
  ⟨503, 20, 4, 4, 70⟩,
  ⟨503, 32, 4, 4, 44⟩,
  ⟨503, 33, 4, 6, 70⟩,
  ⟨503, 34, 4, 6, 70⟩,
  ⟨503, 36, 4, 4, 70⟩,
  ⟨503, 37, 4, 6, 90⟩,
  ⟨503, 48, 4, 4, 70⟩,
  ⟨503, 50, 4, 6, 90⟩,
  ⟨503, 52, 4, 6, 90⟩,
  ⟨503, 64, 4, 4, 44⟩,
  ⟨503, 65, 4, 6, 70⟩,
  ⟨503, 66, 4, 6, 70⟩,
  ⟨503, 68, 4, 4, 70⟩,
  ⟨503, 69, 4, 6, 90⟩,
  ⟨503, 80, 4, 4, 70⟩,
  ⟨503, 82, 4, 6, 90⟩,
  ⟨503, 84, 4, 6, 90⟩,
  ⟨503, 96, 4, 6, 70⟩,
  ⟨503, 97, 4, 8, 92⟩,
  ⟨503, 98, 4, 8, 92⟩,
  ⟨503, 100, 4, 6, 90⟩,
  ⟨503, 101, 4, 8, 106⟩,
  ⟨503, 112, 4, 6, 90⟩,
  ⟨503, 114, 4, 8, 106⟩,
  ⟨503, 116, 4, 8, 106⟩,
  ⟨503, 128, 4, 4, 44⟩,
  ⟨503, 129, 4, 6, 70⟩,
  ⟨503, 130, 4, 6, 70⟩,
  ⟨503, 132, 4, 4, 70⟩,
  ⟨503, 133, 4, 6, 90⟩,
  ⟨503, 144, 4, 4, 70⟩,
  ⟨503, 146, 4, 6, 90⟩,
  ⟨503, 148, 4, 6, 90⟩,
  ⟨503, 160, 4, 6, 70⟩,
  ⟨503, 161, 4, 8, 92⟩,
  ⟨503, 162, 4, 8, 92⟩,
  ⟨503, 164, 4, 6, 90⟩,
  ⟨503, 165, 4, 8, 106⟩,
  ⟨503, 176, 4, 6, 90⟩,
  ⟨503, 178, 4, 8, 106⟩,
  ⟨503, 180, 4, 8, 106⟩,
  ⟨503, 192, 4, 6, 70⟩,
  ⟨503, 193, 4, 8, 92⟩,
  ⟨503, 194, 4, 8, 92⟩,
  ⟨503, 196, 4, 6, 90⟩,
  ⟨503, 197, 4, 8, 106⟩,
  ⟨503, 208, 4, 6, 90⟩,
  ⟨503, 210, 4, 8, 106⟩,
  ⟨503, 212, 4, 8, 106⟩,
  ⟨503, 224, 4, 8, 92⟩,
  ⟨503, 225, 3, 10, 104⟩,
  ⟨503, 226, 3, 10, 104⟩,
  ⟨503, 228, 3, 9, 106⟩,
  ⟨503, 229, 3, 10, 112⟩,
  ⟨503, 240, 3, 9, 106⟩,
  ⟨503, 242, 3, 10, 112⟩,
  ⟨503, 244, 3, 10, 116⟩,
  ⟨503, 256, 4, 4, 44⟩,
  ⟨503, 257, 4, 6, 70⟩,
  ⟨503, 258, 4, 6, 70⟩,
  ⟨503, 260, 4, 4, 70⟩,
  ⟨503, 261, 4, 6, 90⟩,
  ⟨503, 272, 4, 4, 70⟩,
  ⟨503, 274, 4, 6, 90⟩,
  ⟨503, 276, 4, 6, 90⟩,
  ⟨503, 288, 4, 6, 70⟩,
  ⟨503, 289, 4, 8, 92⟩,
  ⟨503, 290, 4, 8, 92⟩,
  ⟨503, 292, 4, 6, 90⟩,
  ⟨503, 293, 4, 8, 106⟩,
  ⟨503, 304, 4, 6, 90⟩,
  ⟨503, 306, 4, 8, 106⟩,
  ⟨503, 308, 4, 8, 106⟩,
  ⟨503, 320, 4, 6, 70⟩]

theorem erdos1011PriceS10A6L5StarRange503J0Keys : erdos1011PriceS10A6L5StarRange503J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange503J0Domain 503 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange503J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange503J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange503J0 {R J : Nat}
    (hR : 503 ≤ R ∧ R < 504) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 321)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange503J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange503J0Keys erdos1011PriceS10A6L5StarRange503J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange503J0
