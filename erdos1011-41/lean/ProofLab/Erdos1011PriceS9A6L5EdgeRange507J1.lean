import ProofLab.Erdos1011PriceS9A6L5EdgeBase

def erdos1011PriceS9A6L5EdgeRange507J1Domain : List Nat := (erdos1011CapUniverse 9 5 6).filter (fun J => decide (321 ≤ J ∧ J < 512))
def erdos1011PriceS9A6L5EdgeRange507J1Table : List Erdos1011PriceWitness := [
  ⟨507, 321, 2, 8, 68⟩,
  ⟨507, 322, 3, 5, 66⟩,
  ⟨507, 328, 3, 5, 66⟩,
  ⟨507, 329, 2, 8, 78⟩,
  ⟨507, 330, 3, 6, 80⟩,
  ⟨507, 336, 2, 8, 68⟩,
  ⟨507, 338, 2, 8, 78⟩,
  ⟨507, 352, 2, 8, 64⟩,
  ⟨507, 353, 2, 8, 74⟩,
  ⟨507, 354, 2, 8, 74⟩,
  ⟨507, 360, 2, 8, 74⟩,
  ⟨507, 361, 2, 8, 84⟩,
  ⟨507, 362, 2, 8, 84⟩,
  ⟨507, 368, 2, 8, 74⟩,
  ⟨507, 370, 2, 8, 84⟩,
  ⟨507, 384, 3, 5, 51⟩,
  ⟨507, 385, 2, 8, 68⟩,
  ⟨507, 386, 3, 5, 66⟩,
  ⟨507, 392, 3, 5, 66⟩,
  ⟨507, 393, 2, 8, 78⟩,
  ⟨507, 394, 3, 6, 80⟩,
  ⟨507, 400, 2, 8, 68⟩,
  ⟨507, 402, 2, 8, 78⟩,
  ⟨507, 416, 2, 8, 64⟩,
  ⟨507, 417, 2, 8, 74⟩,
  ⟨507, 418, 2, 8, 74⟩,
  ⟨507, 424, 2, 8, 74⟩,
  ⟨507, 425, 2, 8, 84⟩,
  ⟨507, 426, 2, 8, 84⟩,
  ⟨507, 432, 2, 8, 74⟩,
  ⟨507, 434, 2, 8, 84⟩,
  ⟨507, 448, 2, 8, 64⟩,
  ⟨507, 449, 2, 8, 74⟩,
  ⟨507, 450, 2, 8, 74⟩,
  ⟨507, 456, 2, 8, 74⟩,
  ⟨507, 457, 2, 8, 84⟩,
  ⟨507, 458, 2, 8, 84⟩,
  ⟨507, 464, 2, 8, 74⟩,
  ⟨507, 466, 2, 8, 84⟩,
  ⟨507, 480, 1, 10, 74⟩,
  ⟨507, 481, 0, 10, 78⟩,
  ⟨507, 482, 0, 10, 78⟩,
  ⟨507, 488, 0, 10, 78⟩,
  ⟨507, 489, 0, 10, 82⟩,
  ⟨507, 490, 0, 10, 82⟩,
  ⟨507, 496, 0, 10, 78⟩,
  ⟨507, 498, 0, 10, 82⟩]

theorem erdos1011PriceS9A6L5EdgeRange507J1Keys : erdos1011PriceS9A6L5EdgeRange507J1Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A6L5EdgeRange507J1Domain 507 1 := by decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange507J1Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 6) erdos1011PriceS9A6L5EdgeLimit erdos1011PriceS9A6L5EdgeBad erdos1011PriceS9A6L5EdgeRange507J1Table = true := by
  decide +kernel

theorem erdos1011PriceS9A6L5EdgeRange507J1 {R J : Nat}
    (hR : 507 ≤ R ∧ R < 508) (hJ : J ∈ erdos1011CapUniverse 9 5 6)
    (hJrange : 321 ≤ J ∧ J < 512)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A6L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS9A6L5EdgeBad) := by
  have hJdom : J ∈ erdos1011PriceS9A6L5EdgeRange507J1Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A6L5EdgeRange507J1Keys erdos1011PriceS9A6L5EdgeRange507J1Check hR hJdom hsub

#print axioms erdos1011PriceS9A6L5EdgeRange507J1
