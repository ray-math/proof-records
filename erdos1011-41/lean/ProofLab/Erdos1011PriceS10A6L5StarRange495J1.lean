import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange495J1Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (321 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange495J1Table : List Erdos1011PriceWitness := [
  ⟨495, 321, 4, 6, 90⟩,
  ⟨495, 322, 4, 8, 92⟩,
  ⟨495, 324, 4, 8, 92⟩,
  ⟨495, 325, 4, 8, 106⟩,
  ⟨495, 328, 4, 6, 90⟩,
  ⟨495, 329, 4, 8, 106⟩,
  ⟨495, 330, 4, 8, 106⟩,
  ⟨495, 352, 4, 8, 92⟩,
  ⟨495, 353, 3, 9, 106⟩,
  ⟨495, 354, 3, 10, 104⟩,
  ⟨495, 356, 3, 10, 104⟩,
  ⟨495, 357, 3, 10, 112⟩,
  ⟨495, 360, 3, 9, 106⟩,
  ⟨495, 361, 3, 10, 116⟩,
  ⟨495, 362, 3, 10, 112⟩,
  ⟨495, 384, 4, 6, 70⟩,
  ⟨495, 385, 4, 6, 90⟩,
  ⟨495, 386, 4, 8, 92⟩,
  ⟨495, 388, 4, 8, 92⟩,
  ⟨495, 389, 4, 8, 106⟩,
  ⟨495, 392, 4, 6, 90⟩,
  ⟨495, 393, 4, 8, 106⟩,
  ⟨495, 394, 4, 8, 106⟩,
  ⟨495, 416, 4, 8, 92⟩,
  ⟨495, 417, 3, 9, 106⟩,
  ⟨495, 418, 3, 10, 104⟩,
  ⟨495, 420, 3, 10, 104⟩,
  ⟨495, 421, 3, 10, 112⟩,
  ⟨495, 424, 3, 9, 106⟩,
  ⟨495, 425, 3, 10, 116⟩,
  ⟨495, 426, 3, 10, 112⟩,
  ⟨495, 448, 4, 8, 92⟩,
  ⟨495, 449, 3, 9, 106⟩,
  ⟨495, 450, 3, 10, 104⟩,
  ⟨495, 452, 3, 10, 104⟩,
  ⟨495, 453, 3, 10, 112⟩,
  ⟨495, 456, 3, 9, 106⟩,
  ⟨495, 457, 3, 10, 116⟩,
  ⟨495, 458, 3, 10, 112⟩,
  ⟨495, 480, 2, 10, 100⟩,
  ⟨495, 481, 2, 10, 104⟩,
  ⟨495, 482, 2, 12, 106⟩,
  ⟨495, 484, 2, 12, 106⟩,
  ⟨495, 485, 0, 12, 104⟩,
  ⟨495, 488, 2, 10, 104⟩,
  ⟨495, 489, 0, 12, 104⟩,
  ⟨495, 490, 0, 12, 104⟩]

theorem erdos1011PriceS10A6L5StarRange495J1Keys : erdos1011PriceS10A6L5StarRange495J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange495J1Domain 495 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange495J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange495J1Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange495J1 {R J : Nat}
    (hR : 495 ≤ R ∧ R < 496) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hJrange : 321 ≤ J ∧ J < 1024)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange495J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange495J1Keys erdos1011PriceS10A6L5StarRange495J1Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange495J1
