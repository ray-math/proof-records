import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1013J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 421))
def erdos1011PriceS10A6L5StarRange1013J0Table : List Erdos1011PriceWitness := [
  ⟨1013, 1, 4, 2, 42⟩,
  ⟨1013, 4, 4, 0, 40⟩,
  ⟨1013, 5, 4, 2, 66⟩,
  ⟨1013, 16, 4, 2, 42⟩,
  ⟨1013, 20, 4, 2, 66⟩,
  ⟨1013, 32, 4, 4, 42⟩,
  ⟨1013, 33, 4, 4, 68⟩,
  ⟨1013, 36, 4, 4, 66⟩,
  ⟨1013, 37, 4, 4, 86⟩,
  ⟨1013, 48, 4, 4, 68⟩,
  ⟨1013, 52, 4, 4, 86⟩,
  ⟨1013, 64, 4, 4, 42⟩,
  ⟨1013, 65, 4, 4, 68⟩,
  ⟨1013, 68, 4, 4, 66⟩,
  ⟨1013, 69, 4, 4, 86⟩,
  ⟨1013, 80, 4, 4, 68⟩,
  ⟨1013, 84, 4, 4, 86⟩,
  ⟨1013, 96, 4, 6, 68⟩,
  ⟨1013, 97, 4, 6, 88⟩,
  ⟨1013, 100, 4, 6, 86⟩,
  ⟨1013, 101, 4, 6, 100⟩,
  ⟨1013, 112, 4, 6, 88⟩,
  ⟨1013, 116, 4, 6, 100⟩,
  ⟨1013, 128, 4, 4, 42⟩,
  ⟨1013, 129, 4, 4, 68⟩,
  ⟨1013, 132, 4, 4, 66⟩,
  ⟨1013, 133, 4, 4, 86⟩,
  ⟨1013, 144, 4, 4, 68⟩,
  ⟨1013, 148, 4, 4, 86⟩,
  ⟨1013, 160, 4, 6, 68⟩,
  ⟨1013, 161, 4, 6, 88⟩,
  ⟨1013, 164, 4, 6, 86⟩,
  ⟨1013, 165, 4, 6, 100⟩,
  ⟨1013, 176, 4, 6, 88⟩,
  ⟨1013, 180, 4, 6, 100⟩,
  ⟨1013, 192, 4, 6, 68⟩,
  ⟨1013, 193, 4, 6, 88⟩,
  ⟨1013, 196, 4, 6, 86⟩,
  ⟨1013, 197, 4, 6, 100⟩,
  ⟨1013, 208, 4, 6, 88⟩,
  ⟨1013, 212, 4, 6, 100⟩,
  ⟨1013, 224, 3, 8, 87⟩,
  ⟨1013, 225, 3, 9, 99⟩,
  ⟨1013, 228, 3, 8, 98⟩,
  ⟨1013, 229, 3, 9, 106⟩,
  ⟨1013, 240, 3, 9, 99⟩,
  ⟨1013, 244, 3, 9, 106⟩,
  ⟨1013, 256, 4, 4, 42⟩,
  ⟨1013, 257, 4, 4, 68⟩,
  ⟨1013, 260, 4, 4, 66⟩,
  ⟨1013, 261, 4, 4, 86⟩,
  ⟨1013, 272, 4, 4, 68⟩,
  ⟨1013, 276, 4, 4, 86⟩,
  ⟨1013, 288, 4, 6, 68⟩,
  ⟨1013, 289, 4, 6, 88⟩,
  ⟨1013, 292, 4, 6, 86⟩,
  ⟨1013, 293, 4, 6, 100⟩,
  ⟨1013, 304, 4, 6, 88⟩,
  ⟨1013, 308, 4, 6, 100⟩,
  ⟨1013, 320, 4, 6, 68⟩,
  ⟨1013, 321, 4, 6, 88⟩,
  ⟨1013, 324, 4, 6, 86⟩,
  ⟨1013, 325, 4, 6, 100⟩,
  ⟨1013, 336, 4, 6, 88⟩,
  ⟨1013, 340, 4, 6, 100⟩,
  ⟨1013, 352, 3, 8, 87⟩,
  ⟨1013, 353, 3, 9, 99⟩,
  ⟨1013, 356, 3, 8, 98⟩,
  ⟨1013, 357, 3, 9, 106⟩,
  ⟨1013, 368, 3, 9, 99⟩,
  ⟨1013, 372, 3, 9, 106⟩,
  ⟨1013, 384, 4, 6, 68⟩,
  ⟨1013, 385, 4, 6, 88⟩,
  ⟨1013, 388, 4, 6, 86⟩,
  ⟨1013, 389, 4, 6, 100⟩,
  ⟨1013, 400, 4, 6, 88⟩,
  ⟨1013, 404, 4, 6, 100⟩,
  ⟨1013, 416, 3, 8, 87⟩,
  ⟨1013, 417, 3, 9, 99⟩,
  ⟨1013, 420, 3, 8, 98⟩]

theorem erdos1011PriceS10A6L5StarRange1013J0Keys : erdos1011PriceS10A6L5StarRange1013J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1013J0Domain 1013 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1013J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1013J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1013J0 {R J : Nat}
    (hR : 1013 ≤ R ∧ R < 1014) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 421)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1013J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1013J0Keys erdos1011PriceS10A6L5StarRange1013J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1013J0
