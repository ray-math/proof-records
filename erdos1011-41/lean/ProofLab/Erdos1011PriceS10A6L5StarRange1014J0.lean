import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange1014J0Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 432))
def erdos1011PriceS10A6L5StarRange1014J0Table : List Erdos1011PriceWitness := [
  ⟨1014, 2, 4, 2, 42⟩,
  ⟨1014, 4, 4, 2, 42⟩,
  ⟨1014, 16, 4, 0, 40⟩,
  ⟨1014, 18, 4, 2, 66⟩,
  ⟨1014, 20, 4, 2, 66⟩,
  ⟨1014, 32, 4, 4, 42⟩,
  ⟨1014, 34, 4, 4, 68⟩,
  ⟨1014, 36, 4, 4, 68⟩,
  ⟨1014, 48, 4, 4, 66⟩,
  ⟨1014, 50, 4, 4, 86⟩,
  ⟨1014, 52, 4, 4, 86⟩,
  ⟨1014, 64, 4, 4, 42⟩,
  ⟨1014, 66, 4, 4, 68⟩,
  ⟨1014, 68, 4, 4, 68⟩,
  ⟨1014, 80, 4, 4, 66⟩,
  ⟨1014, 82, 4, 4, 86⟩,
  ⟨1014, 84, 4, 4, 86⟩,
  ⟨1014, 96, 4, 6, 68⟩,
  ⟨1014, 98, 4, 6, 88⟩,
  ⟨1014, 100, 4, 6, 88⟩,
  ⟨1014, 112, 4, 6, 86⟩,
  ⟨1014, 114, 4, 6, 100⟩,
  ⟨1014, 116, 4, 6, 100⟩,
  ⟨1014, 128, 4, 4, 42⟩,
  ⟨1014, 130, 4, 4, 68⟩,
  ⟨1014, 132, 4, 4, 68⟩,
  ⟨1014, 144, 4, 4, 66⟩,
  ⟨1014, 146, 4, 4, 86⟩,
  ⟨1014, 148, 4, 4, 86⟩,
  ⟨1014, 160, 4, 6, 68⟩,
  ⟨1014, 162, 4, 6, 88⟩,
  ⟨1014, 164, 4, 6, 88⟩,
  ⟨1014, 176, 4, 6, 86⟩,
  ⟨1014, 178, 4, 6, 100⟩,
  ⟨1014, 180, 4, 6, 100⟩,
  ⟨1014, 192, 4, 6, 68⟩,
  ⟨1014, 194, 4, 6, 88⟩,
  ⟨1014, 196, 4, 6, 88⟩,
  ⟨1014, 208, 4, 6, 86⟩,
  ⟨1014, 210, 4, 6, 100⟩,
  ⟨1014, 212, 4, 6, 100⟩,
  ⟨1014, 224, 3, 8, 87⟩,
  ⟨1014, 226, 3, 9, 99⟩,
  ⟨1014, 228, 3, 9, 99⟩,
  ⟨1014, 240, 3, 8, 98⟩,
  ⟨1014, 242, 3, 9, 106⟩,
  ⟨1014, 244, 3, 9, 106⟩,
  ⟨1014, 256, 4, 4, 42⟩,
  ⟨1014, 258, 4, 4, 68⟩,
  ⟨1014, 260, 4, 4, 68⟩,
  ⟨1014, 272, 4, 4, 66⟩,
  ⟨1014, 274, 4, 4, 86⟩,
  ⟨1014, 276, 4, 4, 86⟩,
  ⟨1014, 288, 4, 6, 68⟩,
  ⟨1014, 290, 4, 6, 88⟩,
  ⟨1014, 292, 4, 6, 88⟩,
  ⟨1014, 304, 4, 6, 86⟩,
  ⟨1014, 306, 4, 6, 100⟩,
  ⟨1014, 308, 4, 6, 100⟩,
  ⟨1014, 320, 4, 6, 68⟩,
  ⟨1014, 322, 4, 6, 88⟩,
  ⟨1014, 324, 4, 6, 88⟩,
  ⟨1014, 336, 4, 6, 86⟩,
  ⟨1014, 338, 4, 6, 100⟩,
  ⟨1014, 340, 4, 6, 100⟩,
  ⟨1014, 352, 3, 8, 87⟩,
  ⟨1014, 354, 3, 9, 99⟩,
  ⟨1014, 356, 3, 9, 99⟩,
  ⟨1014, 368, 3, 8, 98⟩,
  ⟨1014, 370, 3, 9, 106⟩,
  ⟨1014, 372, 3, 9, 106⟩,
  ⟨1014, 384, 4, 6, 68⟩,
  ⟨1014, 386, 4, 6, 88⟩,
  ⟨1014, 388, 4, 6, 88⟩,
  ⟨1014, 400, 4, 6, 86⟩,
  ⟨1014, 402, 4, 6, 100⟩,
  ⟨1014, 404, 4, 6, 100⟩,
  ⟨1014, 416, 3, 8, 87⟩,
  ⟨1014, 418, 3, 9, 99⟩,
  ⟨1014, 420, 3, 9, 99⟩]

theorem erdos1011PriceS10A6L5StarRange1014J0Keys : erdos1011PriceS10A6L5StarRange1014J0Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange1014J0Domain 1014 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange1014J0Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange1014J0Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange1014J0 {R J : Nat}
    (hR : 1014 ≤ R ∧ R < 1015) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 0 ≤ J ∧ J < 432)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange1014J0Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange1014J0Keys erdos1011PriceS10A6L5StarRange1014J0Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange1014J0
